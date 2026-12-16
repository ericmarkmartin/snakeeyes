From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary Indexed Forward.
From SnakeEyes.CPython Require Import Fields ReserveCells SizeDispatch SequenceCheck TruthDispatch
  UnicodeJoinFrame UnicodeJoinTyped UnicodeEmpty UnicodeAppendFrame UnicodeAppendStore
  UnicodeAppendTyped.
Require SnakeEyes.CPython.UnicodeFromCode SnakeEyes.Examples.StringMutation.Code.

Local Open Scope Z_scope.

Section Client.
  Context `{!refinedcG Σ}.
  Implicit Types (P R Q : iProp Σ).

  Definition ua_pair_code api e rt :=
    (fntbl_entry api (ua_body e) ∗ ua_type_code (ua_common e) ∗
      fntbl_entry (uj_empty (ua_common e)) (UnicodeFromCode.impl_unicode_get_empty rt))%I.

  Definition ua_text u p P := ua_operand u p P true.

  Lemma ua_text_from u p P t flags :
    feature flags (1 ≪ 28) = true ->
    ua_type_code u -∗
    (□ (P -∗ (object_type p t ∗ type_flags t flags) ∗
       ((object_type p t ∗ type_flags t flags) -∗ P))) -∗ ua_text u p P.
  Proof.
    iIntros (Hfeature) "Hcode Hloan". iPoseProof (ua_operand_from with "Hcode Hloan") as "H".
    by iEval (rewrite Hfeature) in "H".
  Qed.

  Lemma wp_client_append_pair client api e rt pv p q P R Q :
    fntbl_entry client (Code.impl_client_append api) -∗ ua_pair_code api e rt -∗
    loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) -∗
    ua_text (ua_common e) p P -∗ ua_text (ua_common e) q P -∗
    valid_pointer P (empty_unicode rt) -∗ pointer_word pv p -∗ P -∗
    (pointer_word pv p -∗ P -∗
      if bool_decide (p.2 = (empty_unicode rt).2) then ua_take e pv p q Q
      else if bool_decide (q.2 = (empty_unicode rt).2) then Q else R) -∗
    (∀ s, ua_side s pv -∗ uj_args (ua_shared s) p q -∗ uj_temps (ua_shared s) -∗ R -∗
      WPs Goto "#4" {{ ua_blocks e s, ua_post s (λ _, Q) }}) -∗
    WP call_pair client pv q {{ _, Q }}.
  Proof.
    iIntros "Hclient [Hapi [_ Hempty]] Hrt Hl Hr Hz Hslot HP Hpick Hnext".
    iApply (wp_forward_void [("receiver", PtrOp); ("value", PtrOp)] client api
      [val_of_loc pv; val_of_loc q] with "Hclient"); [check_forwarder|check_arguments|].
    by iApply (wp_ua_pair with "Hapi Hempty Hrt Hl Hr Hz Hslot HP Hpick Hnext").
  Qed.
End Client.
