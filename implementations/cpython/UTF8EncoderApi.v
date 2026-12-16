From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Codecs Memory StringBuffers.
From SnakeEyes.CAPI Require Import StringBuffers.
From SnakeEyes.CPython Require Import UTF8ViewFrame UTF8ViewApi UTF8ViewSource
  UTF8FillFrame UTF8FillApi.

Section Encoder.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : buffer_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable ve : view_env.
  Variable e : fill_env.
  Let tm := strings (codecs model).
  Implicit Types (input : loc -> O -> W -> text -> iProp Σ).

  (* Specialize the missing-cache branch without restricting cached
     strings or wrong receivers. An implementation can choose a
     different input proof for each physical string representation. *)
  Definition encoder_case input p x w :=
    match payload tm w x, utf8_cache tm w x with
    | Some s, None => input p x w s
    | _, _ => view_source model runtime receiver ve p x w
    end.

  Definition encoder_protocol input :=
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗
      view_receiver p (bool_decide (is_Some (payload tm w x))) ∗
      (view_receiver p (bool_decide (is_Some (payload tm w x))) -∗ encoder_case input p x w))%I.

  Definition encoder_handles input : Prop :=
    ∀ p x w s, utf8_cache tm w x = None ->
      input p x w s -∗ fill_input model runtime receiver token ve e p x w s.

  Lemma encoder_either left right :
    encoder_handles left -> encoder_handles right ->
    encoder_handles (λ p x w s, left p x w s ∨ right p x w s)%I.
  Proof.
    intros Hl Hr p x w s Hcache. iIntros "[Hl|Hr]".
    - by iApply (Hl _ _ _ _ Hcache with "Hl").
    - by iApply (Hr _ _ _ _ Hcache with "Hr").
  Qed.

  Lemma encoder_fill input :
    encoder_handles input -> encoder_protocol input -∗ fill_protocol model runtime receiver token ve e.
  Proof.
    intros Hinput. iIntros "#H !>" (p x w) "Hp Hw". iDestruct ("H" with "Hp Hw") as "[$ Hsource]".
    iIntros "Htype". iSpecialize ("Hsource" with "Htype").
    rewrite /encoder_case /fill_source. fold tm. destruct (payload tm w x) as [s|]; last done.
    destruct (utf8_cache tm w x) as [saved|] eqn:Hcache; first done.
    by iApply (Hinput _ _ _ _ Hcache with "Hsource").
  Qed.
End Encoder.
