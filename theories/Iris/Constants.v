From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Constants.
From SnakeEyes.Iris Require Import Contract Reference.

Section Constants.
  Context {Σ : gFunctors} {W O E H V I : Type}.
  Variable model : constant_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owns : H -> O -> iProp Σ.
  Variable index : I -> Z -> Prop.
  Variable denotes : V -> option H -> Prop.
  Variable value : H -> V.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> H.
  Local Notation borrow := (current_borrow denotes live address).

  (* The scope of later worlds is the lifetime of this interpreter.
     A constant can be borrowed across another call or a callback. *)
  Definition constant_post (strong : bool) n w err v : iProp Σ :=
    match constant_of_id n with
    | Some c =>
        let obj := Some (constant_object model c) in
        (⌜∀ later, borrow later obj v⌝ ∗
          (if strong then optional_owned denotes owns obj v else emp) ∗ runtime w err)%I
    | None => (⌜denotes v None⌝ ∗ ∃ e after,
        ⌜invalid_constant model n w err e after⌝ ∗ runtime after (Some e))%I
    end.

  Definition constant_spec strong (entry : binding Σ I V) : iProp Σ :=
    (□ ∀ i n w err, ⌜index i n⌝ -∗ runtime w err -∗
      run entry i (constant_post strong n w err))%I.

  Definition identity_post (x y : O) w err n := (⌜identity x y n⌝ ∗ runtime w err)%I.

  Definition identity_spec (entry : binding Σ (H * H) Z) : iProp Σ :=
    (□ ∀ p q x y w err, ⌜borrow w (Some x) (value p)⌝ -∗ ⌜borrow w (Some y) (value q)⌝ -∗
      runtime w err -∗ run entry (p,q) (identity_post x y w err))%I.

  Definition singleton_spec op (entry : binding Σ V Z) : iProp Σ :=
    (□ ∀ v x w err, ⌜borrow w (Some x) v⌝ -∗ runtime w err -∗
      run entry v (identity_post x (constant_object model (singleton_of op)) w err))%I.

  (* Promotion supplies a new root and preserves the identity of the
     handle. This is what lets the result retain its stable borrow. *)
  Definition promote_alias_spec (entry : binding Σ V V) : iProp Σ :=
    (□ ∀ v obj w err, ⌜borrow w obj v⌝ -∗ runtime w err -∗
      run entry v (λ r, ⌜∀ h, denotes v h -> denotes r h⌝ ∗
        optional_owned denotes owns obj r ∗ runtime w err))%I.

  Lemma run_constant_true get test i n c w err :
    index i n -> constant_of_id n = Some c ->
    constant_spec false get -∗ singleton_spec IsTrue test -∗ runtime w err -∗
    run get i (λ v, run test v (λ r, ⌜r = (if c is CTrue then 1 else 0)%Z⌝ ∗ runtime w err))%I.
  Proof.
    iIntros (Hi Hc) "#Hget #Htest Hw".
    iPoseProof ("Hget" $! i n w err with "[//] Hw") as "H".
    iApply (run_wand with "H"). iIntros (v) "H". rewrite /constant_post Hc.
    iDestruct "H" as "(%Hlive & _ & Hw)".
    iPoseProof ("Htest" $! v (constant_object model c) w err with "[] Hw")
      as "H"; first by iPureIntro; apply Hlive.
    iApply (run_wand with "H"). iIntros (r) "[%Hid $]". by iPureIntro; apply true_constant in Hid.
  Qed.

  Lemma run_promote get retain i n w err :
    index i n -> constant_spec false get -∗ promote_alias_spec retain -∗ runtime w err -∗
    run get i (λ v, run retain v (constant_post true n w err)).
  Proof.
    iIntros (Hi) "#Hget #Hretain Hw".
    iPoseProof ("Hget" $! i n w err with "[//] Hw") as "H".
    iApply (run_wand with "H"). iIntros (v) "H".
    rewrite /constant_post. destruct (constant_of_id n) as [c|].
    - iDestruct "H" as "(%Hlive & _ & Hw)".
      iPoseProof ("Hretain" $! v (Some (constant_object model c)) w err with "[] Hw")
        as "H"; first by iPureIntro; apply Hlive.
      iApply (run_wand with "H"). iIntros (r) "(%Hsame & $ & $)".
      iPureIntro. intros later. destruct (Hlive later) as [Hl Hv]. by split; [|apply Hsame].
    - iDestruct "H" as "[%Hnull H]". iDestruct "H" as (e after Hbad) "Hw".
      iPoseProof ("Hretain" $! v None after (Some e) with "[//] Hw") as "H".
      iApply (run_wand with "H"). iIntros (r) "(_ & $ & Hw)". iExists e, after. by iFrame.
  Qed.
End Constants.
