Require Import PolIRs.
Require Import SInstr.
Require Import PolyLang.
Require Import PolyLoop.
Require Import Loop.
Require Import Result.
Require Import OpenScop.
Require Import String.
Require Import ISSWitness.
Require Import TilingWitness.
Require Import ZArith.
Require Import Linalg.

Local Open Scope string_scope.

Module SPolIRs <: POLIRS with Module Instr := SInstr.
  Module Instr := SInstr.
  Module State := State.
  Module Ty := Ty.
  Module PolyLang := PolyLang SInstr.
  Module PolyLoop := PolyLoop SInstr.
  Module Loop := Loop SInstr.
  Parameter scop_scheduler : OpenScop -> result OpenScop.
  Parameter phase_scop_scheduler : OpenScop -> result (OpenScop * OpenScop).
  Parameter identity_tiling_phase_scop_scheduler :
    OpenScop -> result (OpenScop * OpenScop).
  Parameter phase_scop_scheduler_with_iss :
    OpenScop -> result (OpenScop * OpenScop).
  Parameter post_tiling_affine_phase_scop_scheduler :
    OpenScop -> result (OpenScop * (OpenScop * OpenScop)).
  Parameter post_tiling_affine_phase_scop_scheduler_with_iss :
    OpenScop -> result (OpenScop * (OpenScop * OpenScop)).
  Parameter infer_iss_from_source_scop :
    PolyLang.t -> OpenScop -> result (option (PolyLang.t * iss_witness)).
  Parameter infer_tiling_witness_scops :
    OpenScop -> OpenScop -> result (list statement_tiling_witness).

  Definition add_var_nodup (vars : list (Instr.ident * Ty.t)) (v : Instr.ident * Ty.t)
    : list (Instr.ident * Ty.t) :=
    if List.existsb (fun '(id, _) => Instr.ident_eqb id (fst v)) vars
    then vars
    else vars ++ (v :: nil).

  (** OpenScop export of statements whose transformation is not the
      identity (strided loops).  The statement body and its access
      relations are written over the domain iterators, so the slot
      variables of the instruction are replaced by the rows of
      [pi_transformation].  Without this the exported SCoP describes the
      loop as if every slot were the domain iterator.  The Pluto proposal
      is still validated against the original polyhedral program, so this
      export is outside the trusted base. *)
  Definition unit_row (n : nat) (row : list Z * Z) : bool :=
    let '(v, c) := row in
    andb (Z.eqb c 0%Z) (andb (Z.eqb (List.nth n v 0%Z) 1%Z)
    (List.forallb
      (fun p => let '(j, x) := p in orb (Nat.eqb j n) (Z.eqb x 0%Z))
      (List.combine (List.seq 0 (List.length v)) v))).

  Fixpoint identity_rows_from (n : nat) (tf : list (list Z * Z)) : bool :=
    match tf with
    | nil => true
    | row :: tf' => andb (unit_row n row) (identity_rows_from (S n) tf')
    end.

  Definition tf_is_identity (tf : list (list Z * Z)) : bool :=
    identity_rows_from 0 tf.

  Fixpoint compose_row (zs : list Z) (tf : list (list Z * Z)) : list Z * Z :=
    match zs, tf with
    | z :: zs', (v, c) :: tf' =>
        let '(v', c') := compose_row zs' tf' in
        (add_vector (mult_vector z v) v', (z * c + c')%Z)
    | _, _ => (nil, 0%Z)
    end.

  Definition compose_affine (tf : list (list Z * Z)) (aff : list Z * Z)
    : list Z * Z :=
    let '(zs, z) := aff in
    let '(v, c) := compose_row zs tf in
    (v, (c + z)%Z).

  Definition compose_access (tf : list (list Z * Z)) (acc : Instr.ident * list (list Z * Z))
    : Instr.ident * list (list Z * Z) :=
    let '(id, affs) := acc in (id, List.map (compose_affine tf) affs).

  Fixpoint row_terms (j : nat) (v : list Z) : list (nat * Z) :=
    match v with
    | nil => nil
    | x :: v' =>
        if Z.eqb x 0%Z then row_terms (S j) v' else (j, x) :: row_terms (S j) v'
    end.

  Definition row_to_affine_expr (row : list Z * Z) : Instr.affine_expr :=
    let '(v, c) := row in
    let term := fun p : nat * Z =>
      let '(j, x) := p in
      if Z.eqb x 1%Z then Instr.AeVar j else Instr.AeMul x (Instr.AeVar j) in
    match row_terms 0 v with
    | nil => Instr.AeConst c
    | t :: ts =>
        let sum := List.fold_left (fun acc p => Instr.AeAdd acc (term p)) ts (term t) in
        if Z.eqb c 0%Z then sum else Instr.AeAdd sum (Instr.AeConst c)
    end.

  Definition row_to_expr (row : list Z * Z) : Instr.expr :=
    let '(v, c) := row in
    let term := fun p : nat * Z =>
      let '(j, x) := p in
      if Z.eqb x 1%Z then Instr.ExVar j
      else Instr.ExMul (Instr.ExConst x) (Instr.ExVar j) in
    match row_terms 0 v with
    | nil => Instr.ExConst c
    | t :: ts =>
        let sum := List.fold_left (fun acc p => Instr.ExAdd acc (term p)) ts (term t) in
        if Z.eqb c 0%Z then sum else Instr.ExAdd sum (Instr.ExConst c)
    end.

  Fixpoint subst_affine_expr (tf : list (list Z * Z)) (e : Instr.affine_expr)
    : Instr.affine_expr :=
    match e with
    | Instr.AeConst _ => e
    | Instr.AeVar n =>
        match List.nth_error tf n with
        | Some row => row_to_affine_expr row
        | None => e
        end
    | Instr.AeAdd e1 e2 => Instr.AeAdd (subst_affine_expr tf e1) (subst_affine_expr tf e2)
    | Instr.AeSub e1 e2 => Instr.AeSub (subst_affine_expr tf e1) (subst_affine_expr tf e2)
    | Instr.AeMul z e1 => Instr.AeMul z (subst_affine_expr tf e1)
    end.

  Definition subst_access (tf : list (list Z * Z)) (a : Instr.access) : Instr.access :=
    match a with
    | Instr.AcVar _ => a
    | Instr.AcArr id idx => Instr.AcArr id (List.map (subst_affine_expr tf) idx)
    end.

  Fixpoint subst_expr (tf : list (list Z * Z)) (e : Instr.expr) : Instr.expr :=
    match e with
    | Instr.ExConst _ => e
    | Instr.ExFloat _ => e
    | Instr.ExVar n =>
        match List.nth_error tf n with
        | Some row => row_to_expr row
        | None => e
        end
    | Instr.ExAccess a => Instr.ExAccess (subst_access tf a)
    | Instr.ExAdd e1 e2 => Instr.ExAdd (subst_expr tf e1) (subst_expr tf e2)
    | Instr.ExSub e1 e2 => Instr.ExSub (subst_expr tf e1) (subst_expr tf e2)
    | Instr.ExMul e1 e2 => Instr.ExMul (subst_expr tf e1) (subst_expr tf e2)
    | Instr.ExDiv e1 e2 => Instr.ExDiv (subst_expr tf e1) (subst_expr tf e2)
    | Instr.ExLe e1 e2 => Instr.ExLe (subst_expr tf e1) (subst_expr tf e2)
    | Instr.ExEq e1 e2 => Instr.ExEq (subst_expr tf e1) (subst_expr tf e2)
    | Instr.ExAnd e1 e2 => Instr.ExAnd (subst_expr tf e1) (subst_expr tf e2)
    | Instr.ExCall fn args =>
        Instr.ExCall fn
          ((fix go (es : list Instr.expr) : list Instr.expr :=
              match es with
              | nil => nil
              | e1 :: es' => subst_expr tf e1 :: go es'
              end) args)
    | Instr.ExCond c et ef =>
        Instr.ExCond (subst_expr tf c) (subst_expr tf et) (subst_expr tf ef)
    end.

  Definition subst_instr (tf : list (list Z * Z)) (i : Instr.t) : Instr.t :=
    match i with
    | Instr.SSkip => Instr.SSkip
    | Instr.SAssign lhs rhs => Instr.SAssign (subst_access tf lhs) (subst_expr tf rhs)
    end.

  Definition apply_transformation_for_export (pi : PolyLang.PolyInstr)
    : PolyLang.PolyInstr :=
    let tf := PolyLang.pi_transformation pi in
    if tf_is_identity tf then pi
    else
      {|
        PolyLang.pi_depth := PolyLang.pi_depth pi;
        PolyLang.pi_instr := subst_instr tf (PolyLang.pi_instr pi);
        PolyLang.pi_poly := PolyLang.pi_poly pi;
        PolyLang.pi_schedule := PolyLang.pi_schedule pi;
        PolyLang.pi_point_witness := PolyLang.pi_point_witness pi;
        PolyLang.pi_transformation := PolyLang.pi_transformation pi;
        PolyLang.pi_access_transformation := PolyLang.pi_access_transformation pi;
        PolyLang.pi_waccess :=
          List.map (compose_access tf) (PolyLang.pi_waccess pi);
        PolyLang.pi_raccess :=
          List.map (compose_access tf) (PolyLang.pi_raccess pi);
      |}.

  Definition export_pi_for_openscop (varctxt : list Instr.ident) (pi0 : PolyLang.PolyInstr)
    : PolyLang.PolyInstr :=
    let pi := apply_transformation_for_export pi0 in
    let names :=
      List.app (List.map Instr.ident_to_varname varctxt)
        (List.map Instr.iterator_to_varname (List.seq 0 (PolyLang.pi_depth pi))) in
    {|
      PolyLang.pi_depth := PolyLang.pi_depth pi;
      PolyLang.pi_instr := PolyLang.pi_instr pi;
      PolyLang.pi_poly := PolyLang.pi_poly pi;
      PolyLang.pi_schedule := PolyLang.pi_schedule pi;
      PolyLang.pi_point_witness := PolyLang.pi_point_witness pi;
      PolyLang.pi_transformation := PolyLang.pi_transformation pi;
      PolyLang.pi_access_transformation := PolyLang.pi_access_transformation pi;
      PolyLang.pi_waccess := PolyLang.pi_waccess pi;
      PolyLang.pi_raccess :=
        PolyLang.pi_raccess pi ++ Instr.export_scalar_reads names (PolyLang.pi_instr pi);
    |}.

  Definition export_pprog_for_openscop (pol : PolyLang.t) : PolyLang.t :=
    let '(pis, varctxt, vars) := pol in
    let names :=
      List.map Instr.ident_to_varname varctxt in
    let vars' :=
      List.fold_left
        (fun acc pi =>
           List.fold_left add_var_nodup
             (Instr.export_scalar_read_vars
                (List.app names
                   (List.map Instr.iterator_to_varname (List.seq 0 (PolyLang.pi_depth pi))))
                (PolyLang.pi_instr (apply_transformation_for_export pi)))
             acc)
        pis vars in
    (List.map (export_pi_for_openscop varctxt) pis, varctxt, vars').

  Definition to_openscop_source (pol : PolyLang.t) : option OpenScop :=
    PolyLang.to_openscop (export_pprog_for_openscop pol).

  Definition scheduler cpol :=
    match to_openscop_source cpol with
    | Some inscop =>
        match scop_scheduler inscop with
      | Okk outscop =>
          match PolyLang.from_openscop_schedule_only cpol outscop with
          | Okk pol => Okk pol
          | Err msg => Err msg
          end
        | Err msg => Err msg
        end
    | None => Err "Transform pol to openscop failed"
    end.
  Definition affine_scheduler := scheduler.

  Definition export_for_phase_scheduler (cpol: PolyLang.t) : option OpenScop :=
    to_openscop_source cpol.
  Definition export_for_pluto_phase_pipeline := export_for_phase_scheduler.
  Definition to_phase_openscop := export_for_phase_scheduler.
  Definition run_pluto_phase_pipeline := phase_scop_scheduler.
  Definition run_pluto_identity_tiling_pipeline :=
    identity_tiling_phase_scop_scheduler.
  Definition run_pluto_phase_pipeline_with_iss :=
    phase_scop_scheduler_with_iss.
  Definition run_pluto_post_tiling_affine_phase_pipeline :=
    post_tiling_affine_phase_scop_scheduler.
  Definition run_pluto_post_tiling_affine_phase_pipeline_with_iss :=
    post_tiling_affine_phase_scop_scheduler_with_iss.
End SPolIRs.
