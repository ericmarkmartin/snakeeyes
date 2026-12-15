From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text StringFormat OSPrint.
From SnakeEyes.Iris Require Import Contract OSPrint.
From SnakeEyes.CAPI Require Import Binding Memory CString AsciiConversion.
Require SnakeEyes.CAPI.StringBuffers.
Require SnakeEyes.CAPI.VaList.

Section Storage.
  Context `{!refinedcG Σ}.

  Definition space (p : loc) (capacity : nat) : iProp Σ :=
    (∃ data, ⌜p.2 ≠ 0 ∧ length data = S capacity⌝ ∗ p ↦ data)%I.

  (* Both descriptions refer to one block. The first NUL terminates
     the visible output. PyOS_vsnprintf also forces the final byte to
     zero, even for a short result and even on libc failure. *)
  Definition stored (p : loc) (capacity : nat) (contents : text) : iProp Σ :=
    (∃ bs tail pre,
      ⌜p.2 ≠ 0 ∧ byte_val <$> bs = contents ∧ byte0 ∉ bs ∧
        length pre = capacity ∧ StringBuffers.terminated bs ++ tail = pre ++ [zero_byte]⌝ ∗
      p ↦ (pre ++ [zero_byte]))%I.

  Lemma reuse p capacity contents :
    stored p capacity contents -∗ space p capacity.
  Proof.
    iDestruct 1 as (bs tail pre (Hp & _ & _ & Hlen & _)) "Hp".
    iExists (pre ++ [zero_byte]). iFrame. rewrite length_app Hlen /=. iPureIntro. lia.
  Qed.

  Lemma last_byte p capacity contents :
    stored p capacity contents -∗
    (p +ₗ capacity) ↦ [zero_byte] ∗
    ((p +ₗ capacity) ↦ [zero_byte] -∗ stored p capacity contents).
  Proof.
    iDestruct 1 as (bs tail pre (Hp & Hval & Hnul & Hlen & Heq)) "Hp".
    rewrite heap_mapsto_app Hlen. iDestruct "Hp" as "[Hpre $]".
    iIntros "Hlast". iExists bs, tail, pre. rewrite heap_mapsto_app Hlen. by iFrame.
  Qed.

  Lemma as_string p capacity contents :
    stored p capacity contents -∗ cstring p contents ∗ (cstring p contents -∗ space p capacity).
  Proof.
    iDestruct 1 as (bs tail pre (Hp & Hval & Hnul & Hlen & Heq)) "Hp".
    rewrite -Heq heap_mapsto_app. iDestruct "Hp" as "[Hstr Hrest]".
    iSplitL "Hstr"; first by iExists bs; iFrame.
    iIntros "Hstr". iDestruct "Hstr" as (cs (_ & Hcs & _)) "Hcs".
    have Hlength : length (StringBuffers.terminated bs) = length (StringBuffers.terminated cs).
    { rewrite /StringBuffers.terminated !length_fmap !length_app.
      have H := f_equal (@length Z) (eq_trans Hval (eq_sym Hcs)). rewrite !length_fmap in H. lia. }
    iExists (StringBuffers.terminated cs ++ tail). rewrite heap_mapsto_app Hlength.
    iFrame. iPureIntro. split; first done.
    rewrite length_app -Hlength -length_app Heq length_app Hlen /=. lia.
  Qed.
End Storage.

Local Notation input := (loc * Qp)%type.

Definition print_call (api dst : loc) count (p q : loc) :=
  Call (Val api) [Val dst; Val count; Val p; Val q].

Section Print.
  Context `{!refinedcG Σ} {W : Type}.
  Variable platform : formatter W.
  Variable state : W -> iProp Σ.

  Definition entry {A} (arg : A -> input -> loc) api : binding Σ (loc * val * input * input * A) Z :=
    caesium_binding (λ a, let '(dst,count,p,q,args) := a in
      print_call api dst count p.1 (arg args q)) (λ v code, val_to_Z v i32 = Some code).

  Definition print_api api :=
    spec platform state size_arg space stored name (λ (_ : unit) _, emp%I) (λ _, emp%I)
      (entry (λ _ q, q.1) api).

  Definition vprint_api (project : VaList.projection Σ) api :=
    spec platform state size_arg space stored name
      (λ args q, VaList.active project args [VaList.Ptr VaList.CString q.1])
      (VaList.spent project) (entry (λ args _, args) api).

  Definition result dst capacity p q fmt pat arg w code :=
    post platform state stored name (λ _ : unit, emp%I)
      dst capacity p q tt fmt pat arg w code.

  Lemma wp_print api dst count p q capacity fmt pat arg w :
    size_arg count (Z.of_nat (S capacity)) -> permitted capacity -> parse fmt = Some pat ->
    print_api api -∗ space dst capacity -∗ name p fmt -∗ name q arg -∗ state w -∗
    WP print_call api dst count p.1 q.1 {{ v, ∃ code,
      ⌜val_to_Z v i32 = Some code⌝ ∗ result dst capacity p q fmt pat arg w code }}.
  Proof.
    iIntros (Hsize Hcap Hfmt) "#Hapi Hdst Hp Hq Hw".
    by iApply ("Hapi" $! dst count p q tt capacity fmt pat arg w
      with "[] Hdst Hp Hq [] Hw").
  Qed.
End Print.
