From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ParseUnits ParseGrouping ParseNested.
From SnakeEyes.Iris Require Import Contract ParseUnits Bind.

Definition progress_result Y E := (list (progress Y) * status E)%type.

Section Program.
  Context {Σ : gFunctors} {D H Y E : Type}.
  Variable inspect : binding Σ (nat * H) (status E).
  Variable fetch : binding Σ (H * nat) (api_result H (fault E)).
  Variable drop : binding Σ H unit.
  Variable visit : binding Σ (D * H) (unit_result Y (fault E)).
  Local Notation result := (progress_result Y E).
  Local Notation one := (binding Σ H result).
  Local Notation many := (binding Σ (H * nat) result).
  Local Notation blank := (repeat (@Skipped Y)).

  Definition leaf_code (d : D) : one :=
    dispatch (λ h, invoke visit (d,h) (λ r, finish ([step_of r],status_of r))).

  Definition gate_code count width (read : many) : one :=
    dispatch (λ h, invoke inspect (count,h) (λ r,
      match r with
      | Raised e => finish (blank width,Raised e)
      | Returned _ => invoke read (h,0) finish
      end)).

  Definition done_code : many := dispatch (λ _, finish ([],Returned tt)).

  Definition more_code width rest (head : one) (tail : many) : many :=
    dispatch (λ hi, invoke fetch hi (λ got,
      match got with
      | Raised e => finish (blank (width + rest),Raised e)
      | Returned y =>
          invoke head y (λ r, invoke drop y (λ _,
            match r.2 with
            | Raised e => finish (r.1 ++ blank rest,Raised (at_index hi.2 e))
            | Returned _ => invoke tail (hi.1,S hi.2) (λ last, finish (r.1 ++ last.1,last.2))
            end))
      end)).

  Fixpoint walk_code (fs : fields D) : many :=
    match fs with
    | EndFields => done_code
    | Field d rest => more_code 1 (length (leaves rest)) (leaf_code d) (walk_code rest)
    | Group inside rest =>
        let n := length (leaves inside) in
        more_code n (length (leaves rest))
          (gate_code (members inside) n (walk_code inside)) (walk_code rest)
    end.
  Definition group_code fs := gate_code (members fs) (length (leaves fs)) (walk_code fs).

  Variable report : binding Σ (list nat * reason) E.
  Variable undo : binding Σ D unit.

  Definition settle_code : binding Σ (status E) (api_result unit E) :=
    dispatch (λ r,
      match r with
      | Returned _ => finish (Returned tt)
      | Raised (Pending e) => finish (Raised e)
      | Raised (Diagnostic path why) => invoke report (path,why) (λ e, finish (Raised e))
      end).

  (* All temporary sequence items have been released before seterror
     and the common conversion cleanup pass. *)
  Definition group_entry (fs : fields D) : binding Σ H (answer Y E).
  Proof.
    refine {| run := λ h Φ, run (group_code fs) h (λ r,
      run settle_code r.2 (λ out,
        match out with
        | Returned _ => Φ (finished r.1 out)
        | Raised _ => rollback undo (leaves fs) r.1 (Φ (finished r.1 out))
        end)) |}.
    iIntros (h Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (r) "H". iApply (run_wand with "H").
    iIntros ([u|e]) "H"; first by iApply "Hk".
    iApply (rollback_wand with "H"). iApply "Hk".
  Defined.

  Definition lift_visit (raw : binding Σ (D * H) (unit_result Y E)) :
      binding Σ (D * H) (unit_result Y (fault E)) :=
    dispatch (λ a, invoke raw a (λ r, finish (lift r))).
End Program.
