From Stdlib Require Import List ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Construction.
From SnakeEyes.Iris Require Import Contract Reference.
Import ListNotations.

Section Construction.
  Context {Σ : gFunctors} {W O E H V I : Type}.
  Variable model : construction_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable index : I -> Z -> Prop.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.
  Variable receiver loan incoming owns : H -> O -> iProp Σ.
  Variable building : array_kind -> H -> O -> list (option O) -> iProp Σ.

  (* Before publication the constructor returns a private builder. The
     binding supplies the evidence needed to branch on a present handle. *)
  Definition create_spec kind (entry : binding Σ I V) : iProp Σ :=
    (□ ∀ i n w, ⌜index i n⌝ -∗ runtime w None -∗
      run entry i (owned_post runtime denotes
        (λ p x, test p ∗ building kind p x (vacant n)) (create model kind n w)))%I.

  Local Notation setter := (binding Σ (H * I * H) (api_result unit E)).

  Definition fill_spec kind (entry : setter) : iProp Σ :=
    (□ ∀ p i q x slots n y w, ⌜index i n⌝ -∗ building kind p x slots -∗
      incoming q y -∗ runtime w None -∗
      run entry (p,i,q) (λ out, ∃ updated after,
        ⌜fill model kind x slots n y w updated out after⌝ ∗
        building kind p x updated ∗ runtime after (pending_error out)))%I.

  (* The incoming reference is consumed even if the tuple is shared. *)
  Definition shared_tuple_spec (entry : setter) : iProp Σ :=
    (□ ∀ p i q x n y w, ⌜index i n⌝ -∗ ⌜tuple_shared model w x⌝ -∗
      receiver p x -∗ incoming q y -∗ runtime w None -∗
      run entry (p,i,q) (λ out, receiver p x ∗ ∃ e after,
        ⌜out = Raised e ∧ reject_item model SharedTuple y w e after⌝ ∗
        runtime after (Some e)))%I.

  Definition publish : iProp Σ :=
    (□ ∀ kind p x items w err, building kind p x (Some <$> items) -∗ runtime w err -∗
      ⌜contents (arrays model) kind w x = Some items⌝ ∗ owns p x ∗ runtime w err)%I.

  Definition retain_item_spec (entry : binding Σ H V) : iProp Σ :=
    (□ ∀ q y w err, loan q y -∗ runtime w err -∗
      run entry q (λ u, ⌜denotes u (Some q)⌝ ∗ loan q y ∗ incoming q y ∗ runtime w err))%I.

  Definition one_post kind q y w v :=
    (loan q y ∗ owned_post runtime denotes owns (singleton_build model kind y w) v)%I.

  (* The input is retained after allocation succeeds. A vacant in-bounds
     slot guarantees success of the stealing write, so publication can
     take place without inspecting the returned status in the client. *)
  Lemma run_one kind make set retain q y w one zero :
    index one 1 -> index zero 0 ->
    create_spec kind make -∗ fill_spec kind set -∗ retain_item_spec retain -∗
    publish -∗ loan q y -∗ runtime w None -∗
    run make one (λ v,
      (⌜denotes v None⌝ ∗ one_post kind q y w v) ∨
      (∃ p, ⌜denotes v (Some p)⌝ ∗ test p ∗
        run retain q (λ u, ⌜denotes u (Some q)⌝ ∗
          run set (p,zero,q) (λ out, ⌜out = Returned tt⌝ ∗ one_post kind q y w v))))%I.
  Proof.
    iIntros (Hone Hzero) "#Hmake #Hset #Hretain #Hpublish Hq Hw".
    iPoseProof ("Hmake" $! one 1 w with "[//] Hw") as "H".
    iApply (run_wand with "H"). iIntros (v) "H".
    iDestruct "H" as ([x|e] mid Hnew) "[Hcreated Hw]".
    - iDestruct "Hcreated" as (p Hv) "[Ht Hb]".
      iRight. iExists p. iFrame "Ht". iSplit; first done.
      iApply (run_wand with "(Hretain Hq Hw)"). iIntros (u) "($ & Hq & Hin & Hw)".
      iPoseProof ("Hset" $! p zero q x (vacant 1) 0 y mid with "[//] Hb Hin Hw") as "H".
      iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (updated after Hfill) "[Hb Hw]".
      destruct (fill_singleton _ _ _ _ _ _ _ _ Hfill) as [-> [-> Hinstall]].
      iDestruct ("Hpublish" $! kind p x [y] after None with "Hb Hw")
        as "(%Hcontents & Howned & Hw)".
      iSplit; first done. rewrite /one_post. iFrame "Hq". iExists (Returned x), after.
      iSplit; first by iPureIntro; exists mid. iFrame "Hw". iExists p. by iFrame.
    - iDestruct "Hcreated" as %Hv. iLeft. iSplit; first done.
      rewrite /one_post. iFrame "Hq". iExists (Raised e), mid.
      iSplit; first by iPureIntro; exists mid. by iFrame.
  Qed.
End Construction.
