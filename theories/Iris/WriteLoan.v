From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Mutation.
From SnakeEyes.Iris Require Import Contract Effects Argument Loan ItemCalls Mutation.
Require SnakeEyes.Iris.Subscript.

Section Writes.
  Context {Σ : gFunctors} {W O E H : Type}.
  Variable model : write_model W O E.
  Variable kind : write_kind.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Local Notation arg := (O * option O)%type.
  Local Notation op := (binding Σ (arg * O) (api_result unit E)).
  Local Notation writer := (writing hold).

  Definition write_entry_spec (entry : op) : iProp Σ :=
    (□ ∀ a k w, ⌜write_allowed model kind w a.1 k⌝ -∗
      writer a -∗ hold k -∗ runtime w None -∗
      run_effect runtime entry (a,k) (write_call model kind a.1 k a.2) w
        (λ _ _, writer a ∗ hold k))%I.

  (* Keep the source key, receiver and value as separate loans even
     when the same handle supplies several of the arguments. *)
  Lemma export_set resolve entry :
    loan_spec runtime receiver hold resolve -∗ write_entry_spec entry -∗
    set_spec runtime receiver model kind
      (loan_binding (pair_binding (pair_binding resolve resolve) resolve)
        (reindex_binding entry Subscript.set_arguments)).
  Proof.
    iIntros "#Hr #Hentry !>" (p q r x k v w Hvalid) "Hp Hq Hrval Hw".
    iPoseProof (loan_pair runtime receiver hold receiver hold resolve resolve
      with "Hr Hr") as "#Hpair".
    iPoseProof ("Hpair" $! (p,q) (x,k) w with "[Hp Hq] Hw") as "H"; first by iFrame.
    iApply (run_wand (pair_binding resolve resolve) with "H").
    iIntros (args) "(-> & [Hx Hk] & Hclose & Hw)".
    iApply (run_wand resolve with "(Hr Hrval Hw)"). iIntros (actual) "(-> & Hv & Hvalue & Hw)".
    iPoseProof ("Hentry" $! (x,Some v) k w with "[//] [Hx Hv] Hk Hw") as "H"; first by iFrame.
    iApply (run_wand entry with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[[[Hx Hv] Hk] Hw]".
    iDestruct ("Hclose" with "[Hx Hk]") as "[Hp Hq]"; first by iFrame.
    iDestruct ("Hvalue" with "Hv") as "Hrval". iExists after. by iFrame.
  Qed.

  Lemma export_delete resolve entry :
    loan_spec runtime receiver hold resolve -∗ write_entry_spec entry -∗
    delete_spec runtime receiver model kind
      (loan_binding (pair_binding resolve resolve)
        (reindex_binding entry Subscript.delete_arguments)).
  Proof.
    iIntros "#Hr #Hentry !>" (p q x k w Hvalid) "Hp Hq Hw".
    iPoseProof (loan_pair runtime receiver hold receiver hold resolve resolve
      with "Hr Hr") as "#Hpair".
    iPoseProof ("Hpair" $! (p,q) (x,k) w with "[Hp Hq] Hw") as "H"; first by iFrame.
    iApply (run_wand (pair_binding resolve resolve) with "H").
    iIntros (args) "(-> & [Hx Hk] & Hclose & Hw)".
    iPoseProof ("Hentry" $! (x,None) k w with "[//] [Hx] Hk Hw") as "H"; first by iFrame.
    iApply (run_wand entry with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[[[Hx _] Hk] Hw]".
    iDestruct ("Hclose" with "[Hx Hk]") as "[Hp Hq]"; first by iFrame.
    iExists after. by iFrame.
  Qed.
End Writes.
