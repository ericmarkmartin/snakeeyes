From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects OnError Modules ImportCache
  RelativeNames ImportLevel DirectImport CacheStatus CacheConfirmation.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods Loan OperatorPhase
  ScalarLoan ResultLoan CacheConfirm CacheRetirement SuccessLoan OnError LengthConversion
  Realization RealizeEffects Consumption.

Section Selection.
  Context {Σ : gFunctors} {W O P E : Type}.
  Variable m : importer W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation reg := (registry (resolution m)).
  Local Notation release := (release_value (module_ops reg)).
  Local Notation both := (together hold hold).
  Local Notation maybe := (accepted_ref hold).

  Variable copy acquire : binding Σ O (api_result O E).
  Variable drop : binding Σ O unit.
  Variable prune : binding Σ E unit.

  (* Copy the selected object into a new root before releasing either
     occurrence. This order also works when all three denote one object. *)
  Definition pick := cleanup_binding (reindex_binding copy (@snd O O)) (pair_drop drop).
  Definition choose_entry := result_entry acquire pick.
  Local Notation copies := (loan_operation runtime hold hold succeed copy).
  Local Notation acquired := (success_loan runtime hold (λ key x,hold key ∗ hold x)%I
    (obtain m) acquire).

  Lemma implement_pick_with (retain : O -> effect W O E) :
    loan_operation runtime hold hold retain copy -∗ drop_value_spec runtime hold release drop -∗
    consuming runtime both hold (λ a,cleanup (drop_pair release) a (retain a.2)) pick.
  Proof.
    iIntros "#Hcopy #Hdrop".
    iApply (consume_release runtime both hold (λ a,retain a.2)
      (reindex_binding copy (@snd O O)) (drop_pair release) (pair_drop drop) with "[] []").
    - iIntros "!>" ([key x] w) "[Hkey Hx] Hw".
      iApply (run_effect_wand runtime copy x _ _ _ _ with "(Hcopy Hx Hw)").
      iIntros (out next _) "[Hx Hout]". by iFrame.
    - by iApply (implement_pair_drop with "Hdrop").
  Qed.

  Lemma implement_pick :
    copies -∗ drop_value_spec runtime hold release drop -∗
    consuming runtime both hold (λ a,cleanup (drop_pair release) a (succeed a.2)) pick.
  Proof. apply (implement_pick_with succeed). Qed.

  Lemma implement_choose_with (retain : O -> effect W O E) :
    loan_operation runtime hold hold retain copy -∗ acquired -∗ drop_value_spec runtime hold release drop -∗
    consuming runtime hold hold (λ key,select m key retain) choose_entry.
  Proof.
    iIntros "#Hcopy #Hacquire #Hdrop".
    iApply (chain_success runtime hold (λ key x,hold key ∗ hold x)%I
      (obtain m) (λ key x,cleanup (drop_pair release) (key,x) (retain x))
      (λ _,hold) acquire pick with "Hacquire []").
    by iApply (implement_pick_with retain with "Hcopy Hdrop").
  Qed.

  Lemma implement_choose :
    copies -∗ acquired -∗ drop_value_spec runtime hold release drop -∗
    consuming runtime hold hold (λ key,select m key succeed) choose_entry.
  Proof. apply (implement_choose_with succeed). Qed.

  Definition trim_binding (call : binding Σ O (api_result O E)) : binding Σ O (api_result O E).
  Proof.
    refine {| run := λ key Φ,run call key (λ out,
      match out with
      | Returned obj => Φ (Returned obj)
      | Raised e => run prune e (λ _,Φ (Raised e))
      end) |}.
    iIntros (key Φ Ψ) "H Hk". iApply (run_wand call with "H"). iIntros ([obj|e]) "H".
    - by iApply "Hk".
    - iApply (run_wand prune with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Lemma implement_trim call action :
    loan_operation runtime hold hold action call -∗ trim_spec reg runtime prune -∗
    loan_operation runtime hold hold (λ key,ImportLevel.trimmed m (action key)) (trim_binding call).
  Proof.
    iIntros "#Hcall #Htrim !>" (key w) "Hkey Hw".
    iApply (run_wand call with "(Hcall Hkey Hw)"). iIntros ([obj|e]) "H";
      iDestruct "H" as (mid Hstep) "[Hout Hw]".
    - iExists mid. iFrame. iPureIntro. by exists mid.
    - iApply (run_wand prune with "(Htrim Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Htrim) "Hw".
      iExists after. iFrame. iPureIntro. by exists mid.
  Qed.

  Definition direct_entry := trim_binding (chain_binding copy choose_entry).

  Theorem implement_direct_with (retain : O -> effect W O E) :
    loan_operation runtime hold hold retain copy -∗ acquired -∗ drop_value_spec runtime hold release drop -∗
    trim_spec reg runtime prune -∗
    loan_operation runtime hold hold (with_copy m retain) direct_entry.
  Proof.
    iIntros "#Hcopy #Hacquire #Hdrop #Htrim".
    iApply (implement_trim _ (λ key,chain (retain key) (λ abs,select m abs retain))
      with "[] Htrim").
    iApply (chain_consumer with "Hcopy []").
    by iApply (implement_choose_with retain with "Hcopy Hacquire Hdrop").
  Qed.

  Theorem implement_direct :
    copies -∗ acquired -∗ drop_value_spec runtime hold release drop -∗
    trim_spec reg runtime prune -∗
    loan_operation runtime hold hold (direct_step m) direct_entry.
  Proof. apply (implement_direct_with succeed). Qed.

  Lemma realize_direct :
    realizable copy -> realizable acquire -> realizable drop -> realizable prune ->
    realizable direct_entry.
  Proof.
    intros Hc Ha Hd Hp.
    have Hchoice : realizable choose_entry.
    { apply realize_result; first done. apply realize_cleanup.
      - by apply realize_reindex.
      - by apply realize_pair_drop. }
    iIntros (key Φ) "H".
    iMod (realize_chain _ _ Hc Hchoice key _ with "H") as ([x|e]) "H".
    - by iExists (Returned x).
    - iMod (Hp e _ with "H") as (_) "H". by iExists (Raised e).
  Qed.
End Selection.
