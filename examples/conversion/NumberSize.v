From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace IntegerWidths IndexedInteger
  Conversion NumberSize NumberSizeProjection.
Require SnakeEyes.Iris.NumberSize.
From SnakeEyes.CAPI Require Import Binary Reference Conversion NumberSize.
From SnakeEyes.Examples.Conversion Require Import Code.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : indexed_integer W O E.
  Variable policy : overflow_policy W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable allowed : W -> O -> Prop.
  Local Notation valid := (Iris.NumberSize.valid allowed).
  Local Notation key := (live_argument receiver).
  Local Notation contract := (number_spec m policy runtime receiver allowed).

  Theorem wp_number_client client api p q x err w :
    valid w x err ->
    fntbl_entry client (impl_client_number_ssize api) -∗ contract api -∗
    receiver p x -∗ key q err -∗ runtime w None -∗
    WP call_pair client p q {{ number_post m policy runtime receiver p q x err w }}.
  Proof.
    rewrite number_equiv. iIntros (Hvalid) "Hfn #Hapi Hp Hq Hw".
    iApply (wp_forward_pair with "Hfn"). by iApply ("Hapi" with "[//] Hp Hq Hw").
  Qed.

  Theorem wp_number_exact client api p q x err w out after :
    valid w x err -> effect_at (number_size m policy x err) w out after ->
    fntbl_entry client (impl_client_number_ssize api) -∗ contract api -∗
    receiver p x -∗ key q err -∗ runtime w None -∗
    WP call_pair client p q {{ v, ⌜val_to_Z v ssize_t = Some (encode_result id (-1) out).1⌝ ∗
      receiver p x ∗ key q err ∗ runtime after (pending out) }}.
  Proof.
    iIntros (Hvalid Hknown) "Hfn Hapi Hp Hq Hw". iApply (wp_forward_pair with "Hfn").
    by iApply (wp_number_known m policy runtime receiver allowed api p q x err w out after
      Hvalid Hknown with "Hapi Hp Hq Hw").
  Qed.

  (* Even an OverflowError from index acquisition bypasses the filter. *)
  Corollary wp_failed_index client api p q x err w e after :
    valid w x err -> effect_at (index m x) w (Raised e) after ->
    fntbl_entry client (impl_client_number_ssize api) -∗ contract api -∗
    receiver p x -∗ key q err -∗ runtime w None -∗
    WP call_pair client p q {{ v, ⌜val_to_Z v ssize_t = Some (-1)⌝ ∗
      receiver p x ∗ key q err ∗ runtime after (Some e) }}.
  Proof.
    intros Hvalid Hi. apply (wp_number_exact client api p q x err w (Raised e) after Hvalid).
    by apply index_failure.
  Qed.

  Corollary wp_clipped client api p x tmp n w mid ready after :
    effect_at (index m x) w (Returned (tmp,n)) mid ->
    effect_at (read_index m policy n) mid (Returned None) ready ->
    (forall last, release m tmp None ready last <-> last = after) ->
    fntbl_entry client (impl_client_number_ssize api) -∗ contract api -∗
    receiver p x -∗ runtime w None -∗
    WP call_pair client p NULL_loc {{ v, ⌜val_to_Z v ssize_t = Some (clip_index long_max n)⌝ ∗
      receiver p x ∗ runtime after None }}.
  Proof.
    intros Hi Hread Hd.
    have Hstep : effect_at (number_size m policy x None) w
        (Returned (clip_index long_max n)) after.
    { eapply recover_exact; [exact Hi|exact Hread| |exact Hd]. by intros out final. }
    iIntros "Hfn Hapi Hp Hw".
    iPoseProof (wp_number_exact client api p NULL_loc x None w _ after Logic.I Hstep
      with "Hfn Hapi Hp [//] Hw") as "H".
    iApply (wp_wand with "H"). by iIntros (v) "($ & $ & _ & $)".
  Qed.

  Corollary wp_replaced client api p q x cls tmp n w mid ready e final after :
    allowed w cls ->
    effect_at (index m x) w (Returned (tmp,n)) mid ->
    effect_at (read_index m policy n) mid (Returned None) ready ->
    effect_at (reject (A:=Z) (replace_error policy cls x)) ready (Raised e) final ->
    (forall last, release m tmp (Some e) final last <-> last = after) ->
    fntbl_entry client (impl_client_number_ssize api) -∗ contract api -∗
    receiver p x -∗ key q (Some cls) -∗ runtime w None -∗
    WP call_pair client p q {{ v, ⌜val_to_Z v ssize_t = Some (-1)⌝ ∗
      receiver p x ∗ key q (Some cls) ∗ runtime after (Some e) }}.
  Proof.
    intros Hcls Hi Hread Hreplace Hd.
    apply (wp_number_exact client api p q x (Some cls) w (Raised e) after Hcls).
    eapply recover_exact; [exact Hi|exact Hread|exact Hreplace|exact Hd].
  Qed.

  Corollary wp_not_overflow client api p q x err tmp n w mid e ready after :
    valid w x err ->
    effect_at (index m x) w (Returned (tmp,n)) mid ->
    effect_at (read_index m policy n) mid (Raised e) ready ->
    (forall last, release m tmp (Some e) ready last <-> last = after) ->
    fntbl_entry client (impl_client_number_ssize api) -∗ contract api -∗
    receiver p x -∗ key q err -∗ runtime w None -∗
    WP call_pair client p q {{ v, ⌜val_to_Z v ssize_t = Some (-1)⌝ ∗
      receiver p x ∗ key q err ∗ runtime after (Some e) }}.
  Proof.
    intros Hvalid Hi Hread Hd.
    apply (wp_number_exact client api p q x err w (Raised e) after Hvalid).
    eapply keep_exact; [exact Hi|exact Hread|exact Hd].
  Qed.

  Corollary wp_compatible (old : conversion_model W O E) client api p q x err w :
    valid_error old w err ->
    shared_index m old x w -> covers_large m policy old x err w ->
    fntbl_entry client (impl_client_number_ssize api) -∗
    number_spec m policy runtime receiver (exception_class old) api -∗
    receiver p x -∗ key q err -∗ runtime w None -∗
    WP call_pair client p q {{ index_size_post old runtime receiver p q x err w }}.
  Proof.
    iIntros (Hvalid Hshare Hcover) "Hfn Hapi Hp Hq Hw". iApply (wp_forward_pair with "Hfn").
    by iApply (wp_number_compatible m policy old runtime receiver api p q x err w
      Hvalid Hshare Hcover with "Hapi Hp Hq Hw").
  Qed.
End Clients.
