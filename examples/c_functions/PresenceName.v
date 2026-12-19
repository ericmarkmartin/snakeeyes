From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Lookup Errors.
From SnakeEyes.CAPI Require Import Unary Binary.
From SnakeEyes.CPython Require Import SizeDispatch SequenceCheck ReservePool UnicodeAllocatedRows
  PresenceCode ReleaseCode Thread VectorFields VectorDispatchFrame VectorDispatch
  OptionalAttrFrame OptionalAttrSlot OptionalAttrRoute OptionalAttrCustom
  OptionalAttrExceptions OptionalAttrNoArgs.
From SnakeEyes.Examples.Lookup Require Import Code.
From SnakeEyes.Examples.CFunctions Require Import Code PresenceRelay PresenceRelayExceptions.

Local Open Scope Z_scope.

Module PresenceName.
  Section Name.
    Context `{!refinedcG Σ}.

    (* One pair of reads of the name's class and flags supplies both
       the Unicode test and the no-vectorcall dispatch. *)
    Definition header p q t target cls flags :=
      (⌜feature flags (1 ≪ 28) = true ∧ feature flags vector_bit = false⌝ ∗
       object_type p t ∗ getattro_slot t target ∗
       object_type q cls ∗ type_flags cls flags)%I.

    Definition info cls flags := VectorInfo cls flags 0 1.

    Lemma lend p q t target cls flags :
      header p q t target cls flags -∗
      attr_header p q t target ∗ vector_fields q None (info cls flags) ∗
      (attr_header p q t target -∗ vector_fields q None (info cls flags) -∗
        header p q t target cls flags).
    Proof.
      iIntros "(%Hbits & Hp & Hslot & Hq & Hflags)".
      destruct Hbits as [Hunicode Hnone].
      iDestruct (share_error_type with "Hq") as "[Hq Hq']".
      iDestruct (share_unicode_flags with "Hflags") as "[Hflags Hflags']".
      iSplitL "Hp Hslot Hq Hflags".
      { iFrame "Hp Hslot". iExists cls,flags. by iFrame. }
      iSplitL "Hq' Hflags'".
      { rewrite /vector_fields /info /= Hnone. by iFrame. }
      iIntros "(Hp & _ & Hslot) (Hq & Hflags & _)". by iFrame.
    Qed.

    Context {W O E : Type}.
    Variable model : lookup_model W O E.
    Variable view : exception_view W O E.
    Variable runtime : W -> option E -> iProp Σ.
    Variable kind : W -> E -> loc.
    Variable borrow : loc -> O -> iProp Σ.
    Variable own : loc -> E -> iProp Σ.
    Variable other : E -> E -> W -> W -> Prop.
    Variable e : attr_symbols.
    Variable lib : attr_helpers.
    Variable thread : loc.
    Variable vector : vector_symbols.
    Variable owned : loc -> O -> iProp Σ.

    (* The remaining call contract starts at the slower tp_call
       adapter. It receives the caller's exact header resources and
       a clean error indicator, after the two feature tests. *)
    Definition fallback q before err mid :=
      (runtime before None -∗ ∀ n, ⌜val_to_Z n i64 = Some 0⌝ -∗
        WP vector_invoke (vc_fallback vector) thread q NULL_loc n NULL_loc
          {{ v, ⌜v = val_of_loc NULL_loc⌝ ∗ runtime mid (Some err) }})%I.

    Theorem exceptional client api get xdec dec target entry t p q cls flags before err mid :
      attr_custom e target ->
      fntbl_entry client (impl_client_has_attr_checked api) -∗
      fntbl_entry api (impl_PyObject_HasAttrWithError get xdec) -∗
      fntbl_entry xdec (ReleaseCode.impl_Py_XDECREF dec) -∗
      fntbl_entry get (optional_attribute e) -∗ attr_checks e -∗
      fntbl_entry (fn_loc target) (impl_client_relay entry) -∗
      attr_helper_entries e lib -∗ attr_helper_access model view runtime kind borrow own other e lib thread -∗
      noargs_entry vector entry -∗ thread_get runtime (vc_get vector) thread -∗
      vd_entries runtime owned vector thread -∗
      header p q t target cls flags -∗ runtime before None -∗
      (header p q t target cls flags -∗ fallback q before err mid) -∗
      WP call_pair client p q {{ v, ⌜val_to_Z v i32 = Some (PresenceRelay.status model err)⌝ ∗
        PresenceRelay.after model runtime err mid }}.
    Proof.
      iIntros (Hcustom) "Hclient Hapi Hx Hget Hcheck Hrelay Hentries Haccess
        Hfn Hthread Hdispatch Hheader Hw Hcall".
      iDestruct (lend with "Hheader") as "(Hheader & Hinfo & Hrestore)".
      iApply (PresenceRelayExceptions.exceptional model view runtime kind borrow own other
        e lib thread client api get xdec dec target entry t p q err mid Hcustom
        with "Hclient Hapi Hx Hget Hcheck Hrelay Hentries Haccess Hheader").
      iIntros "Hheader". iApply (wp_noargs_fallback with "Hfn Hthread Hdispatch Hinfo Hw").
      iIntros "Hinfo Hw". by iApply ("Hcall" with "(Hrestore Hheader Hinfo) Hw").
    Qed.
  End Name.
End PresenceName.
