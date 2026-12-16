From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects GlobalLookup.
From SnakeEyes.Iris Require Import Contract Effects Methods OperatorPhase.

(* Namespace bindings keep their own references to the dictionaries.
   They borrow the name. A hit supplies one owned result and a miss
   leaves the name available for the next namespace. *)
Section Global.
  Context {Σ : gFunctors} {W Id E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation found := (api_result (option Id) E).
  Local Notation result := (api_result Id E).

  Definition probe_spec (read : Id -> effect W (option Id) E)
      (entry : binding Σ Id found) :=
    (□ ∀ name w, hold name -∗ runtime w None -∗
      run_effect runtime entry name (read name) w
        (λ out _, hold name ∗ success_refs (accepted_ref hold) out))%I.

  Definition resolve_spec (action : Id -> effect W Id E) (entry : binding Σ Id result) :=
    (□ ∀ name w, hold name -∗ runtime w None -∗
      run_effect runtime entry name (action name) w
        (λ out _, hold name ∗ success_refs hold out))%I.

  Variable globals builtins : Id -> effect W (option Id) E.
  Variable missing : Id -> W -> E -> W -> Prop.
  Variable first second : binding Σ Id found.
  Variable failure : binding Σ Id result.

  Definition resolve_binding :=
    phase_binding (namespace_case first second) failure global_order.

  (* Reuse the ordered search protocol. In this application, only a
     checked miss can decline. The original exception is forwarded
     without running any more lookups or the name-error constructor. *)
  Theorem implement_globals :
    probe_spec globals first -∗ probe_spec builtins second -∗
    resolve_spec (λ name, reject (missing name)) failure -∗
    resolve_spec (resolve_name globals builtins missing) resolve_binding.
  Proof.
    iIntros "#Hglobal #Hbuiltin #Hfail !>" (name w) "Hkey Hw".
    iPoseProof (run_operator_phase runtime (hold name) hold
      (namespace_case (globals name) (builtins name)) (reject (missing name))
      (namespace_case first second) failure name global_order w with "[] [] Hkey Hw") as "H".
    - iIntros "!>" ([|] mid _) "Hkey Hw"; [by iApply ("Hbuiltin" with "Hkey Hw")|by iApply ("Hglobal" with "Hkey Hw")].
    - iIntros "!>" (mid) "Hkey Hw". by iApply ("Hfail" with "Hkey Hw").
    - iApply (run_wand with "H"). iIntros (out) "Hr".
      iDestruct "Hr" as (after Hstep) "[Hrefs Hw]". iExists after. iFrame.
      iPureIntro. by apply name_phase.
  Qed.
End Global.
