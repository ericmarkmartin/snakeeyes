From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text SysObjects.
From SnakeEyes.Iris Require Import Contract Effects Reference OptionalObject.

Section System.
  Context {Σ : gFunctors} {W O E H V S : Type}.
  Variable m : system W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable bytes : S -> text -> iProp Σ.
  Variable argument : H -> option O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> H.
  Variable owned : H -> O -> iProp Σ.
  Local Notation borrow := (current_borrow denotes live address).

  Definition get_spec (entry : binding Σ S V) : iProp Σ :=
    (□ ∀ p key w err, bytes p key -∗ runtime w err -∗
      run entry p (λ v, bytes p key ∗ ∃ obj after, ⌜get_object m key err w obj after⌝ ∗
        ⌜borrow after obj v⌝ ∗ runtime after err))%I.

  Definition set_spec (entry : binding Σ (S * H) (api_result unit E)) : iProp Σ :=
    (□ ∀ p h key value w, bytes p key -∗ argument h value -∗ runtime w None -∗
      run_effect runtime entry (p,h) (set_object m key value) w
        (λ _ _, bytes p key ∗ argument h value))%I.

  Definition options_spec (entry : binding Σ unit V) : iProp Σ :=
    (□ ∀ w, ⌜retained m live w⌝ -∗ runtime w None -∗
      run entry tt (λ v, ∃ out after, ⌜options m w out after⌝ ∗
        ⌜borrow after (encode_result (@Some O) None out).1 v⌝ ∗ runtime after (pending out)))%I.

  Definition reset_spec (entry : binding Σ unit unit) : iProp Σ :=
    (□ ∀ w, runtime w None -∗
      run entry tt (λ _, ∃ after, ⌜reset m w after⌝ ∗ runtime after None))%I.

  (* Before initialization CPython discards its pending warning options
     without accessing an interpreter's sys dictionary. *)
  Definition preinit_spec (preinit : list text -> iProp Σ)
      (entry : binding Σ unit unit) : iProp Σ :=
    (□ ∀ queued, preinit queued -∗ run entry tt (λ _, preinit []))%I.

  Definition held p key w err v : iProp Σ :=
    (bytes p key ∗ ∃ obj after, ⌜get_object m key err w obj after⌝ ∗
      optional_owned denotes owned obj v ∗ runtime after err)%I.

  Lemma run_hold get promote p key w err :
    get_spec get -∗ promote_spec runtime denotes owned live address promote -∗
    bytes p key -∗ runtime w err -∗
    run get p (λ v, run promote v (held p key w err)).
  Proof.
    iIntros "#Hget #Hpromote Hp Hw".
    iApply (run_wand with "(Hget Hp Hw)"). iIntros (v) "[Hp H]".
    iDestruct "H" as (obj after Hget Hv) "Hw".
    iPoseProof ("Hpromote" $! v obj after err with "[//] Hw") as "H".
    iApply (run_wand with "H"). iIntros (r) "[Href Hw]". iFrame "Hp".
    iExists obj, after. by iFrame.
  Qed.

  Lemma run_hold_options get promote w :
    retained m live w ->
    options_spec get -∗ promote_spec runtime denotes owned live address promote -∗
    runtime w None -∗
    run get tt (λ v, run promote v (owned_post runtime denotes owned (options m w))).
  Proof.
    iIntros (Hlive) "#Hget #Hpromote Hw".
    iApply (run_wand with "(Hget [//] Hw)"). iIntros (v) "H".
    iDestruct "H" as (out after Hget Hv) "Hw".
    iPoseProof ("Hpromote" $! v (encode_result (@Some O) None out).1 after (pending out)
      with "[//] Hw") as "H".
    iApply (run_wand with "H"). iIntros (r) "[Href Hw]".
    iExists out, after. destruct out; by iFrame.
  Qed.
End System.
