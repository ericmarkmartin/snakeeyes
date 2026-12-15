From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects IteratorAcquisition.
From SnakeEyes.Iris Require Import Contract Effects Methods RootedOperation ExceptionFilter
  Realization.

Section Acquisition.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable get : O -> effect W O E.
  Variable matches : E -> bool.
  Variable explain : O -> E -> W -> E -> W -> Prop.
  Local Notation acquire := (binding Σ O (api_result O E)).
  Local Notation diagnose := (binding Σ (O * E) E).

  (* A caller can lend a receiver or message throughout acquisition,
     including to the operation which constructs the replacement error. *)
  Variable carried : iProp Σ.
  Definition explanation_spec (replace : diagnose) : iProp Σ :=
    (□ ∀ x original w, ⌜matches original = true⌝ -∗
      carried -∗ hold x -∗ runtime w (Some original) -∗
      run replace (x,original) (λ e, ∃ after, ⌜explain x original w e after⌝ ∗
        carried ∗ hold x ∗ runtime after (Some e)))%I.

  Definition checked_binding (entry : acquire) (test : binding Σ E bool)
      (replace : diagnose) : acquire.
  Proof.
    refine {| run := λ x Φ, run entry x (λ out, match out with
    | Returned it => Φ (Returned it)
    | Raised e => run test e (λ b, if b then run replace (x,e) (λ new, Φ (Raised new))
                                   else Φ (Raised e))
    end) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros ([it|e]) "H".
    - by iApply "Hk".
    - iApply (run_wand with "H"). iIntros ([|]) "H".
      + iApply (run_wand with "H"). iIntros (new) "H". by iApply "Hk".
      + by iApply "Hk".
  Defined.

  Lemma run_checked entry test replace x w :
    rooted_operation runtime hold get entry -∗
    exception_test_spec runtime matches test -∗ explanation_spec replace -∗
    carried -∗ hold x -∗ runtime w None -∗
    run_effect runtime (checked_binding entry test replace) x
      (checked_get get matches explain x) w
      (λ out _, carried ∗ hold x ∗ success_refs hold out).
  Proof.
    iIntros "#Hget #Htest #Hreplace Hcarry Hx Hw".
    iApply (run_wand entry with "(Hget Hx Hw)"). iIntros (out) "H".
    iDestruct "H" as (mid Hget) "([Hx Hit] & Hw)". destruct out as [it|e].
    - iExists mid. iFrame. iPureIntro. by apply checked_returned.
    - iApply (run_wand test with "(Htest Hw)"). iIntros (b) "(-> & Hw)".
      destruct (matches e) eqn:Htype.
      + iApply (run_wand replace with "(Hreplace [//] Hcarry Hx Hw)"). iIntros (new) "H".
        iDestruct "H" as (after Hfail) "(Hcarry & Hx & Hw)". iExists after. iFrame.
        iPureIntro. apply checked_raised. right. by exists e, mid.
      + iExists mid. iFrame. iPureIntro. apply checked_raised. by left.
  Qed.

  Lemma realize_checked entry test replace :
    realizable entry -> realizable test -> realizable replace ->
    realizable (checked_binding entry test replace).
  Proof.
    iIntros (Hget Htest Hreplace x Φ) "H". iMod (Hget x _ with "H") as ([it|e]) "H".
    - by iExists (Returned it).
    - iMod (Htest e _ with "H") as ([]) "H".
      + iMod (Hreplace (x,e) _ with "H") as (new) "H". by iExists (Raised new).
      + by iExists (Raised e).
  Qed.
End Acquisition.
