From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Text ParseArgs ParseKeywords
  ParseUnits ParseViews ParseScalars KeywordEvaluate KeywordFinalizer KeywordFrames
  BufferAccess BufferExports.
From SnakeEyes.Iris Require Import Contract Ownership KeywordFrames KeywordParticipant.
From SnakeEyes.CAPI Require Import Forward Reference AsciiConversion ParseArgs ParseKeywords
  ParseChoice ParseTail SparsePinned BufferAccess KeywordMixed.
Require SnakeEyes.CAPI.ParseGuards SnakeEyes.CAPI.ParseScalars SnakeEyes.CAPI.VaList.
From SnakeEyes.Examples.ParseSparse Require Import Code.
Local Open Scope string_scope.
Local Open Scope list_scope.

(* The graph interpreter uses exclusive logical cells. Its Caesium
   specialization requires a physical implementation of the same call
   protocol, including the buffer ticket and the pointer/int stores. *)
Section Client.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (world * option nat * option nat)}.
  Context {B T : Type}.
  Variable γ : object_names.
  Variable η : gname.
  Variable address : nat -> loc.
  Variable base : B -> loc.
  Variable auxiliary : loc -> issued T nat B -> iProp Σ.
  Variable ticket : T -> export_view nat B -> iProp Σ.

  Definition receiver (h : loc) x := (⌜address x = h⌝ ∗ root γ x)%I.
  Definition handle h x := live_argument receiver h (Some x).
  Definition exported p :=
    (∃ i, ⌜provider i = KeywordFinalizer.exporter ∧ satisfies 0 (contents i)⌝ ∗
       view_fields address base auxiliary p i ∗ ticket (ticket_id i) (registration i) ∗
       root γ KeywordFinalizer.exporter)%I.

  Local Notation destination := (format * loc + ParseScalars.output + ParseGuards.output)%type.
  Definition storage a (d : destination) (st : cell_state value) : iProp Σ :=
    match a,d with
    | Export,inl (inl (TextBuffer,p)) =>
        match st with
        | Unchanged | Refused => view_space p
        | Stored Ticket => exported p
        | Disposed Ticket => cleared_view p
        | _ => False%I
        end
    | Optional,inr (None,q,old) =>
        match st with
        | Unchanged | Refused => cell q old
        | Stored (Pointer x) => cell q (val_of_loc (address x))
        | _ => False%I
        end
    | Test,inl (inr (Predicate,n,prev)) =>
        match st with
        | Unchanged | Refused => ParseScalars.saved i32 n prev
        | Stored (Scalar z) => ParseScalars.stored i32 n z
        | _ => False%I
        end
    | _,_ => False%I
    end.

  Local Notation live := (runtime γ η).
  Local Notation parser := (units KeywordFinalizer.model).
  Local Notation slots := (kinds false).
  Definition ordinary := mixed_direct abi pair parser operations allowed live receiver storage slots.
  Definition via project :=
    mixed_list abi SparsePinned.tail pair parser operations allowed live receiver storage project slots.

  Lemma wp_ordinary client api :
    fntbl_entry client (impl_client_sparse api) -∗ ordinary api -∗ ordinary client.
  Proof.
    refine (wp_mixed_direct abi pair parser operations allowed live receiver storage
      slots ["view";"middle";"flag"] client api _ _); [done|check_forwarder].
  Qed.

  Lemma wp_via project client api :
    fntbl_entry client (impl_client_sparse_v api) -∗ via project api -∗ via project client.
  Proof.
    refine (wp_mixed_list abi SparsePinned.tail pair parser operations allowed live receiver
      storage project slots "cursor" client api _). check_forwarder.
  Qed.

  Definition post h k f ns p q old n fmt how (v : val) :=
    (handle h tuple ∗ handle k dictionary ∗ name f fmt ∗ keyword_names ns sparse_names ∗
      ⌜val_to_Z v i32 = Some (encode_result (λ _,1) 0 (KeywordFinalizer.status how)).1⌝ ∗
      (match how with KeywordFinalizer.Add => exported p | _ => cleared_view p end) ∗
      cell q old ∗ ParseScalars.stored i32 n 1 ∗ retired γ KeywordFinalizer.predicate ∗
      live (KeywordFinalizer.finished how) (pending (KeywordFinalizer.status how)))%I.

  Lemma wp_entry {C} (pass : C -> list destination -> list loc) cursor
      client h k f ns a p q old n prev fmt how :
    matches_body KeywordParticipant.bytes fmt ->
    mixed_api abi pair parser operations allowed live receiver storage pass cursor slots client -∗
    handle h tuple -∗ handle k dictionary -∗ name f fmt -∗ keyword_names ns sparse_names -∗
    cursor a (destinations p None q old n prev) -∗ view_space p -∗ cell q old -∗
    ParseScalars.saved i32 n prev -∗ live (start how) None -∗
    WP keyword_call ParseArgs.supplied client
      (h,k,f,ns,tt,pass a (destinations p None q old n prev)) {{ v,
      cursor a (destinations p None q old n prev) ∗ post h k f ns p q old n fmt how v }}.
  Proof.
    iIntros (Hfmt) "Hentry Hh Hk Hf Hns Hc Hp Hq Hn Hw".
    iPoseProof (wp_mixed abi pair parser operations allowed live receiver storage pass cursor
      slots client h k f ns a (destinations p None q old n prev) specification (start how)
      Runtime.SparsePinned.limits fmt sparse_names tuple (Some dictionary)
      [KeywordFinalizer.exporter] (KeywordFinalizer.count how)
      (sample_profile _ _ _ _ _ Hfmt) eq_refl
      with "Hentry Hh Hk Hf Hns Hc [Hp Hq Hn] Hw") as "H"; first by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "(Hh & Hk & Hf & Hns & $ & H)".
    iDestruct "H" as (r last [Hv Hrun]) "[Hslots Hw]".
    apply (paths how) in Hrun as [-> ->].
    iDestruct "Hslots" as "(Hp & Hq & Hn & _)".
    iAssert (retired γ KeywordFinalizer.predicate) as "#Hdead".
    { iDestruct "Hw" as (rs _) "(_ & _ & _ & _ & Hdead)". done. }
    rewrite /post. iFrame "Hh Hk Hf Hns Hq Hn".
    iSplit; first done. iSplitL "Hp"; first by destruct how.
    by iSplit.
  Qed.

  Theorem wp_finalizer client api h k f ns p q old n prev fmt how :
    matches_body KeywordParticipant.bytes fmt ->
    fntbl_entry client (impl_client_sparse api) -∗ ordinary api -∗
    handle h tuple -∗ handle k dictionary -∗ name f fmt -∗ keyword_names ns sparse_names -∗
    view_space p -∗ cell q old -∗ ParseScalars.saved i32 n prev -∗ live (start how) None -∗
    WP keyword_call ParseArgs.supplied client (h,k,f,ns,tt,[p;q;n])
      {{ post h k f ns p q old n fmt how }}.
  Proof.
    iIntros (Hfmt) "Hfn Hapi Hh Hk Hf Hns Hp Hq Hn Hw".
    iPoseProof (wp_ordinary with "Hfn Hapi") as "Hclient".
    iPoseProof (wp_entry (λ _ : unit, flat_map (spread abi)) (λ _ _, emp%I)
      client h k f ns tt p q old n prev fmt how Hfmt
      with "Hclient Hh Hk Hf Hns [] Hp Hq Hn Hw") as "H"; first done.
    iApply (wp_wand with "H"). by iIntros (v) "[_ $]".
  Qed.

  Theorem wp_finalizer_cursor project client api h k f ns a p q old n prev fmt how :
    matches_body KeywordParticipant.bytes fmt ->
    fntbl_entry client (impl_client_sparse_v api) -∗ via project api -∗
    handle h tuple -∗ handle k dictionary -∗ name f fmt -∗ keyword_names ns sparse_names -∗
    VaList.active project a (flat_map (cursor_args SparsePinned.tail)
      (destinations p None q old n prev)) -∗
    view_space p -∗ cell q old -∗ ParseScalars.saved i32 n prev -∗ live (start how) None -∗
    WP keyword_call ParseArgs.supplied client (h,k,f,ns,tt,[a]) {{ v,
      VaList.active project a (flat_map (cursor_args SparsePinned.tail)
        (destinations p None q old n prev)) ∗ post h k f ns p q old n fmt how v }}.
  Proof.
    iIntros (Hfmt) "Hfn Hapi".
    iPoseProof (wp_via with "Hfn Hapi") as "Hclient".
    iApply (wp_entry (λ a : loc, λ _, [a])
      (λ a ds, VaList.active project a (flat_map (cursor_args SparsePinned.tail) ds))
      client h k f ns a p q old n prev fmt how Hfmt with "Hclient").
  Qed.
End Client.
