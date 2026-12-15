From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Constants.
From SnakeEyes.Iris Require Import Contract.
Require SnakeEyes.Iris.Constants.
From SnakeEyes.CAPI Require Import Unary Binary Reference Binding Keyed OptionalObject.

Inductive constant_access := StrongConstant | BorrowConstant.

Section Constants.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : constant_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned_ref : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  (* W ranges over the lifetime of this interpreter. The borrowed address
     stays valid after other API calls, including callbacks. *)
  Definition constant_post access n w err v : iProp Σ :=
    match constant_of_id n with
    | Some c =>
        let obj := Some (constant_object model c) in
        (⌜∀ later, borrowed live address later obj v⌝ ∗
          (if access is StrongConstant then optional_ref owned_ref obj v else emp) ∗
          runtime w err)%I
    | None => (⌜val_to_loc v = Some NULL_loc⌝ ∗ ∃ e after,
        ⌜invalid_constant model n w err e after⌝ ∗ runtime after (Some e))%I
    end.

  Definition constant_spec access (api : loc) : iProp Σ :=
    (□ ∀ v n w err, ⌜val_to_Z v u32 = Some n⌝ -∗ runtime w err -∗
      WP Call (Val api) [Val v] {{ constant_post access n w err }})%I.

  Definition identity_post (x y : O) w err v : iProp Σ :=
    (⌜∃ n, val_to_Z v i32 = Some n /\ identity x y n⌝ ∗ runtime w err)%I.

  (* Aliases need only one proof of liveness. No __eq__ or __bool__ call. *)
  Definition identity_spec (api : loc) : iProp Σ :=
    (□ ∀ p q x y w err,
      ⌜borrowed live address w (Some x) (val_of_loc p)⌝ -∗
      ⌜borrowed live address w (Some y) (val_of_loc q)⌝ -∗ runtime w err -∗
      WP call_pair api p q {{ identity_post x y w err }})%I.

  Definition singleton_spec op (api : loc) : iProp Σ :=
    (□ ∀ v x w err, ⌜borrowed live address w (Some x) v⌝ -∗ runtime w err -∗
      WP Call (Val api) [Val v]
        {{ identity_post x (constant_object model (singleton_of op)) w err }})%I.

  Definition is_strong access := if access is StrongConstant then true else false.
  Definition constant_id v n := val_to_Z v u32 = Some n.
  Definition constant_entry (api : loc) : binding Σ val val :=
    projected_binding (λ v, Call (Val api) [Val v]) id.
  Definition identity_entry api : binding Σ (loc * loc) Z :=
    caesium_binding (key_expr api) (λ v n, val_to_Z v i32 = Some n).
  Definition singleton_entry (api : loc) : binding Σ val Z :=
    caesium_binding (λ v, Call (Val api) [Val v]) (λ v n, val_to_Z v i32 = Some n).

  Theorem constant_post_equiv access n w err v :
    constant_post access n w err v ⊣⊢ Iris.Constants.constant_post model runtime owned_ref
      pointer_value live address (is_strong access) n w err v.
  Proof.
    unfold constant_post, Iris.Constants.constant_post. destruct (constant_of_id n), access; done.
  Qed.

  Theorem constant_spec_equiv access api :
    constant_spec access api ⊣⊢ Iris.Constants.constant_spec model runtime owned_ref
      constant_id pointer_value live address (is_strong access) (constant_entry api).
  Proof.
    iSplit; iIntros "#Hapi !>" (v n w err Hi) "Hw";
      iPoseProof ("Hapi" $! v n w err with "[//] Hw") as "H";
      iApply (wp_wand with "H"); iIntros (r) "H".
    - by rewrite -constant_post_equiv.
    - by rewrite constant_post_equiv.
  Qed.

  Theorem identity_spec_equiv api :
    identity_spec api ⊣⊢ Iris.Constants.identity_spec runtime pointer_value val_of_loc
      live address (identity_entry api).
  Proof.
    iSplit; iIntros "#Hapi !>" (p q x y w err Hx Hy) "Hw";
      iPoseProof ("Hapi" $! p q x y w err with "[//] [//] Hw") as "H";
      iApply (wp_wand with "H"); iIntros (r) "H".
    - iDestruct "H" as "[%Hid Hw]". destruct Hid as [n [Hz Hid]]. iExists n. by iFrame.
    - iDestruct "H" as (n Hz) "[%Hid $]". iPureIntro. by exists n.
  Qed.

  Theorem singleton_spec_equiv op api :
    singleton_spec op api ⊣⊢ Iris.Constants.singleton_spec model runtime pointer_value
      live address op (singleton_entry api).
  Proof.
    iSplit; iIntros "#Hapi !>" (v x w err Hx) "Hw";
      iPoseProof ("Hapi" $! v x w err with "[//] Hw") as "H";
      iApply (wp_wand with "H"); iIntros (r) "H".
    - iDestruct "H" as "[%Hid Hw]". destruct Hid as [n [Hz Hid]]. iExists n. by iFrame.
    - iDestruct "H" as (n Hz) "[%Hid $]". iPureIntro. by exists n.
  Qed.

  Theorem promote_alias_spec_equiv api :
    xnewref_spec runtime owned_ref live address api ⊣⊢
    Iris.Constants.promote_alias_spec runtime owned_ref pointer_value live address (promotion_entry api).
  Proof.
    iSplit; iIntros "#Hapi !>" (v item w err Hlive) "Hw";
      iPoseProof ("Hapi" $! v item w err with "[] Hw") as "H";
      [by iPureIntro; apply borrowed_equiv| |by iPureIntro; apply borrowed_equiv|];
      iApply (wp_wand with "H"); iIntros (r) "(%Hsame & Href & $)".
    - iSplit; last by rewrite -optional_ref_equiv.
      iPureIntro. intros [p|]; simpl; by rewrite Hsame.
    - iSplit; last by rewrite optional_ref_equiv.
      iPureIntro. destruct item as [x|].
      + destruct Hlive as [Hl Hv]. destruct (Hsame (Some (address w x)) Hv) as [Hr _].
        simpl in Hr. by rewrite Hr (proj1 Hv).
      + specialize (Hsame None Hlive). simpl in Hsame, Hlive. by rewrite Hsame Hlive.
  Qed.

  Lemma wp_constant_true_calls get test v n c w err :
    constant_id v n -> constant_of_id n = Some c ->
    constant_spec BorrowConstant get -∗ singleton_spec IsTrue test -∗ runtime w err -∗
    WP Call (Val get) [Val v] {{ ptr, WP Call (Val test) [Val ptr] {{ r,
      ⌜val_to_Z r i32 = Some (if c is CTrue then 1 else 0)⌝ ∗ runtime w err }} }}.
  Proof.
    iIntros (Hi Hc) "Hget Htest Hw".
    iEval (rewrite constant_spec_equiv) in "Hget".
    iEval (rewrite singleton_spec_equiv) in "Htest".
    iPoseProof (Iris.Constants.run_constant_true model runtime owned_ref constant_id pointer_value
      live address (constant_entry get) (singleton_entry test) v n c w err Hi Hc
      with "Hget Htest Hw") as "H".
    iApply (wp_wand with "H"). iIntros (ptr) "H".
    iApply (wp_wand with "H"). iIntros (r) "H". iDestruct "H" as (k Hk) "[%Heq $]".
    by subst k.
  Qed.

  Lemma wp_promote_constant_calls get retain v n w err :
    constant_id v n -> constant_spec BorrowConstant get -∗
    xnewref_spec runtime owned_ref live address retain -∗ runtime w err -∗
    WP Call (Val get) [Val v] {{ ptr,
      WP Call (Val retain) [Val ptr] {{ constant_post StrongConstant n w err }} }}.
  Proof.
    iIntros (Hi) "Hget Hretain Hw".
    iEval (rewrite constant_spec_equiv) in "Hget".
    iEval (rewrite promote_alias_spec_equiv) in "Hretain".
    iPoseProof (Iris.Constants.run_promote model runtime owned_ref constant_id pointer_value
      live address (constant_entry get) (promotion_entry retain) v n w err Hi
      with "Hget Hretain Hw") as "H".
    iApply (wp_wand with "H"). iIntros (ptr) "H".
    iApply (wp_wand with "H"). iIntros (r) "H". by rewrite constant_post_equiv.
  Qed.
End Constants.
