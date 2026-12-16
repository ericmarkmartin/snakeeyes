From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Ternary Reference Construction PointerArray Stack.
From SnakeEyes.CPython Require Import Fields ListSetWrite TupleArrayFrame Payload.
From SnakeEyes.CPython Require Import Increment CountWord SizeDispatch SequenceCheck ReferenceCounts
  ReservePool ListRuntime ListSetRelease TupleSetFrame TupleUnique TupleSet TuplePrivate TupleReject.
From SnakeEyes.Examples.Construction Require Import Code Proof.

Local Open Scope Z_scope.

Section Invalid.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation model := (storage_construction effects).
  Local Notation owned := (counted_owned γ ptr).

  Local Notation cls := (family_class effects TuplePayload).
  Local Notation building := (private_tuple γ ptr outside effects).
  Implicit Types (slots : list (option Id)) (x y : Id).

  Definition private_receiver flags kind p x slots :=
    (⌜kind = TuplePayload ∧ p = ptr x⌝ ∗ type_flags (ptr cls) flags ∗ building x slots)%I.

  (* PyTuple_SetItem checks uniqueness before indexing. A private tuple
     always passes that check, even when the supplied index is invalid. *)
  Lemma wp_invalid_check e api x slots iv i q flags (Φ : val -> iProp Σ) :
    val_to_Z iv i64 = Some i -> at_index slots i = None ->
    feature flags (1 ≪ 26) = true ->
    tuple_set_entries e api -∗ type_flags (ptr cls) flags -∗ building x slots -∗
    (type_flags (ptr cls) flags -∗ building x slots -∗ tuple_refused e false q Φ) -∗
    WP call_three api (ptr x) iv q {{ Φ }}.
  Proof.
    iIntros (Hi Hslot Hflag) "Hentries Hflags Hb Hnext".
    iDestruct "Hb" as "(%Hout & #Hbound & Hlo & Hhi & Htype & Hsize & Hsat & Harray & Hroots)".
    iApply (wp_PyTuple_SetItem e api (ptr x) (ptr cls) flags 1 (tuple_slot ptr <$> slots)
      _ _ _ _ Hi with "Hentries [$Htype $Hflags $Hlo $Hhi]").
    rewrite /tuple_attempt Hflag length_fmap at_index_fmap Hslot. iFrame "Hsize".
    iIntros "(Htype & Hflags & Hlo & Hhi) Hsize".
    iApply ("Hnext" with "Hflags"). rewrite /private_tuple. by iFrame "Hbound ∗".
  Qed.

  Definition invalid_slot_spec flags api :=
    (□ ∀ p iv q x slots i y w,
       ⌜val_to_Z iv i64 = Some i⌝ -∗ ⌜at_index slots i = None⌝ -∗
       private_receiver flags TuplePayload p x slots -∗
       optional_ref owned (Some y) (val_of_loc q) -∗ runtime w None -∗
       WP call_three api p iv q
         {{ fill_post model runtime (private_receiver flags) TuplePayload p x slots i y w }})%I.

  Theorem wp_tuple_invalid e api flags :
    feature flags (1 ≪ 26) = true ->
    (∀ x w, on_item_release effects x w w) ->
    tuple_set_entries e api -∗
    list_release_entries token γ η ptr outside resident reserve effects (ts_xdec e) -∗
    tuple_report effects runtime e false -∗ invalid_slot_spec flags api.
  Proof.
    iIntros (Hflag Hsame) "#Hentries Hdrop #Hreport".
    iPoseProof (wp_list_release _ _ _ _ _ _ _ _ _ Hsame with "Hdrop") as "#Hrelease".
    iIntros "!>" (p iv q x slots i y w Hi Hslot) "(%Hp & Hflags & Hb) Hq Hw".
    destruct Hp as [_ ->].
    iApply (wp_invalid_check e api x slots iv i q flags _ Hi Hslot Hflag with "Hentries Hflags Hb").
    iIntros "Hflags Hb". iApply (wp_tuple_refused effects runtime owned e false q y w _ with "Hrelease Hreport Hq Hw").
    iIntros (err after Hstep) "Hstatus".
    iExists slots, (Raised err), after. iSplit.
    - iPureIntro. eapply Refused with (why := InvalidSlot); [done|by left|done].
    - iSplitR "Hstatus"; last by iExact "Hstatus".
      rewrite /private_receiver. iSplit; first done. by iFrame.
  Qed.

  Theorem wp_client_tuple_invalid e client api flags :
    feature flags (1 ≪ 26) = true ->
    (∀ x w, on_item_release effects x w w) ->
    fntbl_entry client (impl_client_tuple_fill api) -∗ tuple_set_entries e api -∗
    list_release_entries token γ η ptr outside resident reserve effects (ts_xdec e) -∗
    tuple_report effects runtime e false -∗ invalid_slot_spec flags client.
  Proof.
    iIntros (Hflag Hsame) "#Hclient Hentries Hdrop Hreport".
    iPoseProof (wp_tuple_invalid _ _ _ Hflag Hsame with "Hentries Hdrop Hreport") as "#Hapi".
    iIntros "!>" (p iv q x slots i y w Hi Hslot) "Hb Hq Hw".
    iApply (wp_forward_three _ _ (IntOp i64) with "Hclient");
      [exact (val_to_Z_length _ _ _ Hi)|exact (mem_cast_id_int _ _ _ Hi)|].
    iApply ("Hapi" $! p iv q x slots i y w with "[] [] Hb Hq Hw"); done.
  Qed.
End Invalid.
