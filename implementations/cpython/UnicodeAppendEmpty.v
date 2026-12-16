From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import Fields ReserveCells SizeDispatch SequenceCheck TruthDispatch
  Increment UnicodeJoinFrame UnicodeEmpty UnicodeAppendTyped UnicodeAppendPair
  UnicodeAppendTransfer.
Require SnakeEyes.CPython.UnicodeFromCode SnakeEyes.Examples.StringMutation.Code.

Local Open Scope Z_scope.

Section Empty.
  Context `{!refinedcG Σ}.
  Implicit Types (P Q : iProp Σ).

  Theorem wp_client_append_empty_left client api e rt dealloc pv q P Q :
    fntbl_entry client (Code.impl_client_append api) -∗ ua_pair_code api e rt -∗
    loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) -∗
    ua_transfer_code e dealloc -∗ ua_transfer dealloc (empty_unicode rt) q Q -∗
    ua_text (ua_common e) (empty_unicode rt) P -∗ ua_text (ua_common e) q P -∗
    pointer_word pv (empty_unicode rt) -∗ P -∗
    WP call_pair client pv q {{ _, pointer_word pv q ∗ P ∗ Q }}.
  Proof.
    iIntros "Hclient Hcode Hrt Htransfer Hcounts #Hleft #Hright Hslot HP".
    iPoseProof "Hleft" as "[#Hz _]".
    iApply (wp_client_append_pair _ _ _ _ _ _ _ _ False%I with
      "Hclient Hcode Hrt Hleft Hright Hz Hslot HP [-] []"); last by iIntros (s) "_ _ _ []".
    iIntros "Hslot HP". rewrite bool_decide_eq_true_2; last done.
    iApply (ua_take_counts with "Htransfer Hcounts Hslot"). iIntros "Hslot HQ". by iFrame.
  Qed.

  (* No count access on this path. The slot retains p, even when p
     denotes a Unicode subtype rather than an exact str. *)
  Theorem wp_client_append_empty_right client api e rt pv p P :
    p.2 ≠ (empty_unicode rt).2 ->
    fntbl_entry client (Code.impl_client_append api) -∗ ua_pair_code api e rt -∗
    loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) -∗
    ua_text (ua_common e) p P -∗ ua_text (ua_common e) (empty_unicode rt) P -∗
    pointer_word pv p -∗ P -∗
    WP call_pair client pv (empty_unicode rt) {{ _, pointer_word pv p ∗ P }}.
  Proof.
    iIntros (Hnonempty) "Hclient Hcode Hrt #Hleft #Hright Hslot HP".
    iPoseProof "Hright" as "[#Hz _]".
    iApply (wp_client_append_pair _ _ _ _ _ _ _ _ False%I with
      "Hclient Hcode Hrt Hleft Hright Hz Hslot HP [] []"); last by iIntros (s) "_ _ _ []".
    iIntros "Hslot HP". rewrite bool_decide_false; last done.
    rewrite bool_decide_eq_true_2; last done. by iFrame.
  Qed.

  (* One type field, one flag word, one count, and one caller slot.
     The second shortcut is never taken. *)
  Corollary wp_client_append_self_empty client api e rt dealloc pv t flags :
    feature flags (1 ≪ 28) = true ->
    fntbl_entry client (Code.impl_client_append api) -∗ ua_pair_code api e rt -∗
    loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) -∗
    ua_transfer_code e dealloc -∗ ua_empty_count (empty_unicode rt) -∗
    pointer_word pv (empty_unicode rt) -∗ object_type (empty_unicode rt) t -∗ type_flags t flags -∗
    WP call_pair client pv (empty_unicode rt) {{ _,
      pointer_word pv (empty_unicode rt) ∗
      (object_type (empty_unicode rt) t ∗ type_flags t flags) ∗ ua_empty_count (empty_unicode rt) }}.
  Proof.
    iIntros (Hfeature) "Hclient #Hcode Hrt Htransfer Hcounts Hslot Hp Hflags".
    iPoseProof "Hcode" as "(_ & #Htype & _)".
    iAssert (ua_text (ua_common e) (empty_unicode rt)
       (object_type (empty_unicode rt) t ∗ type_flags t flags)) as "#Htext".
    { iApply (ua_text_from _ _ _ _ _ Hfeature with "Htype").
      iIntros "!> $". by iIntros "$". }
    iApply (wp_client_append_empty_left with
      "Hclient Hcode Hrt Htransfer [Hcounts] Htext Htext Hslot [$Hp $Hflags]").
    by iApply ua_transfer_self.
  Qed.

  (* The two operand types need only advertise the Unicode feature.
     In particular no conversion to the exact base type takes place. *)
  Corollary wp_client_append_take client api e rt dealloc pv q t u left right n :
    feature left (1 ≪ 28) = true -> feature right (1 ≪ 28) = true -> 0 < n ->
    fntbl_entry client (Code.impl_client_append api) -∗ ua_pair_code api e rt -∗
    loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) -∗
    ua_transfer_code e dealloc -∗ ua_empty_count (empty_unicode rt) -∗ low_count q n -∗
    pointer_word pv (empty_unicode rt) -∗ object_type (empty_unicode rt) t -∗ type_flags t left -∗
    object_type q u -∗ type_flags u right -∗
    WP call_pair client pv q {{ _,
      pointer_word pv q ∗
      ((object_type (empty_unicode rt) t ∗ type_flags t left) ∗ (object_type q u ∗ type_flags u right)) ∗
      ua_empty_count (empty_unicode rt) ∗ low_count q (incremented n) }}.
  Proof.
    iIntros (Hl Hr Hn) "Hclient #Hcode Hrt Htransfer Hcounts Hn Hslot Hp Hl Hq Hr".
    iPoseProof "Hcode" as "(_ & #Htype & _)".
    iApply (wp_client_append_empty_left _ _ _ _ _ _ _
      ((object_type (empty_unicode rt) t ∗ type_flags t left) ∗ (object_type q u ∗ type_flags u right))%I
      with "Hclient Hcode Hrt Htransfer [Hcounts Hn] [] [] Hslot [$Hp $Hl $Hq $Hr]").
    - by iApply (ua_transfer_empty _ _ _ _ Hn with "Hcounts Hn").
    - iApply (ua_text_from _ _ _ _ _ Hl with "Htype").
      iIntros "!> [$ Hright] Hleft". by iFrame.
    - iApply (ua_text_from _ _ _ _ _ Hr with "Htype").
      iIntros "!> [Hleft $] Hright". by iFrame.
  Qed.
End Empty.
