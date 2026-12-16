From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import SizeDispatch SequenceCheck TruthDispatch Retain
  UnicodeJoinFrame UnicodeConcatSelect UnicodeFromObject UnicodeFromExact UnicodeEmpty
  UnicodeJoinTyped.
Require SnakeEyes.CPython.ProtocolCode SnakeEyes.CPython.UnicodeFromCode.
Require SnakeEyes.Examples.Text.Code.

Local Open Scope Z_scope.

Definition uc_other rt (p q : loc) :=
  if bool_decide (p.2 = (empty_unicode rt).2) then q else p.

Section Shortcuts.
  Context `{!refinedcG Σ}.

  Definition uc_empty_code api e f rt :=
    (fntbl_entry api (uc_body e) ∗ fntbl_entry (uc_ensure e) (uc_ensure_body e) ∗
      fntbl_entry (uj_feature (uc_common e)) ProtocolCode.impl_PyType_HasFeature ∗
      fntbl_entry (uj_empty (uc_common e)) (UnicodeFromCode.impl_unicode_get_empty rt) ∗
      uf_exact_entries e f)%I.

  (* Both type words are read before the singleton comparison. The
     result owns one new reference to the selected operand. If both
     operands are empty the first comparison selects the right one. *)
  Theorem wp_client_concat_empty client api e f rt p q flags (Q : iProp Σ) :
    feature flags (1 ≪ 28) = true -> (p = empty_unicode rt ∨ q = empty_unicode rt) ->
    fntbl_entry client (Code.impl_client_concat api) -∗ uc_empty_code api e f rt -∗
    loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) -∗
    uj_pair p q (uf_type f) -∗ type_flags (uf_type f) flags -∗
    can_retain (uc_other rt p q) Q -∗
    WP call_pair client p q {{ v, ⌜v = val_of_loc (uc_other rt p q)⌝ ∗
      uj_pair p q (uf_type f) ∗ type_flags (uf_type f) flags ∗ Q }}.
  Proof.
    iIntros (Hflags Hem) "Hclient (Hapi & Hensure & Hfeature & Hempty & #Hfrom)
      Hrt [Hp Hq] Hflags Hretain".
    iApply (wp_forward_pair with "Hclient").
    iApply (wp_uc_shortcuts _ _ _ _ False%I with "Hapi Hensure [-]"); last by iIntros (s) "_ _ []".
    iPoseProof "Hfrom" as "(_ & Htype & _)".
    iApply (uc_checked_pair _ _ _ _ _ _ _ Hflags with "Htype Hfeature Hp Hq Hflags").
    iIntros "Hp Hq Hflags".
    iDestruct (uj_pair_live p q (uf_type f)) as "[#HpLive #HqLive]".
    iAssert (valid_pointer (uj_pair p q (uf_type f)) (empty_unicode rt)) as "#Hz".
    { destruct Hem as [->| ->]; done. }
    iApply (uj_singleton with "Hempty Hrt HpLive HqLive Hz [$Hp $Hq]").
    iIntros "[Hp Hq]". rewrite /uc_other. case_bool_decide as Hleft.
    - iPoseProof (wp_from_exact with "Hfrom Hq Hflags Hretain") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "(-> & Hq & Hflags & HQ)". by iFrame.
    - rewrite bool_decide_eq_true_2; last by destruct Hem as [->| ->].
      iPoseProof (wp_from_exact with "Hfrom Hp Hflags Hretain") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "(-> & Hp & Hflags & HQ)". by iFrame.
  Qed.
End Shortcuts.
