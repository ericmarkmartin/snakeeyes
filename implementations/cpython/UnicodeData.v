From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import UnicodeDataCode UnicodeState UnicodeFlags
  UnicodeInline UnicodeIndirect.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record data_links := DataLinks {
  data_compact_flag : loc;
  data_ascii_flag : loc;
  data_inline : loc;
  data_indirect : loc
}.

Definition data_body e :=
  impl_PyUnicode_DATA (data_compact_flag e) (data_inline e) (data_indirect e).

Inductive unicode_path :=
  | CompactData (ascii : bool)
  | IndirectData (dest : loc).

Definition data_pointer p path :=
  match path with CompactData a => inline_data p a | IndirectData q => q end.

Definition data_compact path :=
  match path with CompactData _ => true | IndirectData _ => false end.

Definition data_helper e (compact : bool) :=
  if compact then data_inline e else data_indirect e.

Section Data.
  Context `{!refinedcG Σ}.

  (* Only link the helper used on this path. Both projected flag
     accessors are named separately from the original dispatcher. *)
  Definition data_entries api e path :=
    (fntbl_entry api (data_body e) ∗
     fntbl_entry (data_compact_flag e) impl_snakeeyes_unicode_compact ∗
     match path with
     | CompactData _ =>
         fntbl_entry (data_inline e) (impl__PyUnicode_COMPACT_DATA (data_ascii_flag e)) ∗
         fntbl_entry (data_ascii_flag e) impl_snakeeyes_unicode_ascii
     | IndirectData _ =>
         fntbl_entry (data_indirect e) impl__PyUnicode_NONCOMPACT_DATA
     end)%I.

  Definition data_fields p n path :=
    (⌜flag_bit n 5 = bool_to_Z (data_compact path)⌝ ∗
     match path with
     | CompactData a => ⌜flag_bit n 6 = bool_to_Z a⌝ ∗ loc_in_bounds (inline_data p a) 0
     | IndirectData dest => indirect_slot p dest
     end)%I.

  Theorem wp_data_dispatch api e p compact (Φ : val -> iProp Σ) :
    fntbl_entry api (data_body e) -∗
    WP call_ptr (data_compact_flag e) p {{ v,
      ⌜val_to_Z v u32 = Some (bool_to_Z compact)⌝ ∗
      WP call_ptr (data_helper e compact) p {{ Φ }} }} -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros "#Hfn Hflag".
    iApply (wp_pointer_blocks "op" with "Hfn"); [done|done|done|].
    iIntros (a Ha) "Ha". data_jump.
    iApply (wps_unicode_flag _ _ _ _ _ _ _ _ _ _ Ha with "Ha Hflag"). iIntros "Ha Hcall".
    destruct compact; [data_jump|data_jump; data_jump];
      wps_bind; iApply (wp_call_pointer _ _ _ _ Ha with "Ha"); iIntros "Ha";
      iApply (wp_wand with "Hcall"); iIntros (v) "Hresult"; iApply wps_return.
    all: iSplitL "Ha"; [by iApply (forget_pointer with "Ha")|done].
  Qed.

  Theorem wp_PyUnicode_DATA_from api e p n path (P : iProp Σ) :
    state_access p n P -∗
    data_entries api e path -∗ P -∗ data_fields p n path -∗
    WP call_ptr api p {{ v,
      ⌜v = val_of_loc (data_pointer p path)⌝ ∗ P ∗ data_fields p n path }}.
  Proof.
    iIntros "#Hloan (Hfn & Hflag & Hentry) Hstate [%Hcompact Hfields]".
    iApply (wp_data_dispatch _ _ _ (data_compact path) with "Hfn").
    iPoseProof (wp_snakeeyes_unicode_compact_from with "Hloan Hflag Hstate") as "Htest".
    iApply (wp_wand with "Htest"). iIntros (v) "[%Hv Hstate]".
    iSplit; first by iPureIntro; rewrite Hv Hcompact.
    destruct path as [ascii|dest].
    - iDestruct "Hentry" as "[Hinline Hascii]". iDestruct "Hfields" as "[%Hflag #Hbound]".
      iPoseProof (wp_compact_data_from _ _ _ _ _ _ Hflag with "Hloan Hinline Hascii Hstate Hbound") as "Hrun".
      iApply (wp_wand with "Hrun"). iIntros (r) "[$ $]".
      rewrite /data_fields. by iFrame "Hbound".
    - iPoseProof (wp_noncompact_data with "Hentry Hfields") as "Hrun".
      iApply (wp_wand with "Hrun"). iIntros (r) "[$ Hslot]".
      rewrite /data_fields. by iFrame.
  Qed.

  Theorem wp_PyUnicode_DATA api e p n path :
    data_entries api e path -∗ state_byte p n -∗ data_fields p n path -∗
    WP call_ptr api p {{ v,
      ⌜v = val_of_loc (data_pointer p path)⌝ ∗ state_byte p n ∗ data_fields p n path }}.
  Proof.
    iIntros "Hentries Hstate Hfields".
    iApply (wp_PyUnicode_DATA_from with "[] Hentries Hstate Hfields"). iApply state_access_byte.
  Qed.
End Data.
