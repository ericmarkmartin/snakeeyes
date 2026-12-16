From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Ssize Stack Branch IntBranch.
From SnakeEyes.CPython Require Import Fields Payload ReserveCells IndexedFrame ListExtendCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record extension_symbols := ExtensionSymbols {
  xl_size : loc; xt_size : loc; xe_feature : loc; xe_set : loc;
  xe_size : loc; xe_type : loc; xe_new : loc; xe_pre : loc; xe_resize : loc
}.

Definition extension_body e :=
  impl_list_extend_fast (xl_size e) (xt_size e) (xe_feature e) (xe_set e)
    (xe_size e) (xe_type e) (xe_new e) (xe_pre e) (xe_resize e).

Record extension_frame := ExtensionFrame {
  xf_self : loc; xf_source : loc; xf_i : loc; xf_obj : loc;
  xf_dst : loc; xf_m : loc; xf_src : loc; xf_n : loc
}.

Definition extension_locals f := [xf_i f; xf_obj f; xf_dst f; xf_m f; xf_src f; xf_n f].
Definition extension_blocks e f :=
  indexed_blocks (extension_body e) "self" "iterable" (xf_self f) (xf_source f)
    (extension_locals f).

Ltac extension_jump :=
  iApply wps_goto; [rewrite /extension_blocks /indexed_blocks lookup_fmap; done|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition extension_post e f Φ :=
    pair_post (extension_body e) (xf_self f) (xf_source f) (extension_locals f) Φ.

  Definition extension_scratch f :=
    (xf_i f ↦|it_layout i64| ∗ xf_obj f ↦|void*| ∗ xf_dst f ↦|void*| ∗ xf_src f ↦|void*|)%I.

  Definition extension_args f p q :=
    (pointer_word (xf_self f) p ∗ pointer_word (xf_source f) q)%I.

  Definition extension_start f p q :=
    (extension_args f p q ∗ extension_scratch f ∗
     xf_m f ↦|it_layout i64| ∗ xf_n f ↦|it_layout i64|)%I.

  Lemma wp_extension_frame e api p q Φ :
    fntbl_entry api (extension_body e) -∗
    (∀ f, extension_start f p q -∗
      WPs Goto "#0" {{ extension_blocks e f, extension_post e f Φ }}) -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "Hapi Hnext".
    iApply (wp_pair_frame (extension_body e) "self" "iterable" _ _ _ _ eq_refl eq_refl
      with "Hapi").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|i [|o [|dst [|m [|src [|n [|? ?]]]]]]]; try discriminate.
    iDestruct "Hlocals" as "(Hi & Ho & Hd & Hm & Hs & Hn & _)".
    iApply ("Hnext" $! (ExtensionFrame a b i o dst m src n)).
    rewrite /extension_start /extension_args /extension_scratch /pointer_word /=. by iFrame.
  Qed.

  Lemma extension_close e f p q Φ v :
    extension_start f p q -∗ Φ v -∗ extension_post e f Φ v.
  Proof.
    iIntros "((Ha & Hb) & (Hi & Ho & Hd & Hs) & Hm & Hn) HΦ".
    iPoseProof (forget_word with "Ha") as "Ha". iPoseProof (forget_word with "Hb") as "Hb".
    rewrite /extension_post /pair_post /extension_locals /indexed_locals /=. by iFrame.
  Qed.
End Frame.
