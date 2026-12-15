From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text WideText.
From SnakeEyes.Iris Require Import Contract WideText.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Ssize Reference Binding ObjectCall.

Definition unit_type repr := match repr with UCS4 => u32 | Wide => i32 end.
Definition units repr (data : text) : val := flat_map (λ c, i2v c (unit_type repr)) data.

Lemma units_length repr data : length (units repr data) = (4 * length data)%nat.
Proof.
  induction data as [|c data IH]; first done.
  change (length (i2v c (unit_type repr) ++ units repr data) = (4 * length (c :: data))%nat).
  rewrite length_app i2v_length IH. destruct repr; simpl; lia.
Qed.

Lemma ucs4_value c : codepoint c -> val_to_Z (i2v c u32) u32 = Some c.
Proof.
  intros Hc. have Hfit : c ∈ u32.
  { change (0 <= c <= 4294967295). unfold codepoint in Hc. lia. }
  destruct (val_of_Z_is_Some None u32 c Hfit) as [v Hv].
  rewrite /i2v Hv /=. eapply val_to_of_Z. exact Hv.
Qed.

Definition transfer_flag v flag :=
  exists n, val_to_Z v i32 = Some n /\ flag = bool_decide (n ≠ 0).

Section Storage.
  Context `{!refinedcG Σ}.

  Definition source (p : loc) n input : iProp Σ :=
    match input with
    | None => ⌜p = NULL_loc⌝%I
    | Some data =>
        let chars := if decide (n = -1) then terminated data else data in
        (⌜p.2 ≠ 0 ∧ has_layout_loc p (it_layout i32) ∧ Forall (λ c, c ∈ i32) data⌝ ∗
         p ↦ units Wide chars)%I
    end.

  (* The unused suffix is preserved byte-for-byte. It may still contain
     uninitialized memory. The null target supports a length query. *)
  Definition target repr (p : loc) cap (saved : option val) written : iProp Σ :=
    match saved with
    | None => ⌜p = NULL_loc ∧ written = []⌝%I
    | Some old =>
        let bytes := units repr written in
        (⌜p.2 ≠ 0 ∧ has_layout_loc p (it_layout (unit_type repr)) ∧
          (4 * Z.to_nat cap <= length old)%nat ∧ (length bytes <= length old)%nat⌝ ∗
         p ↦ (bytes ++ skipn (length bytes) old))%I
    end.

  Definition count_slot (p : loc) saved : iProp Σ :=
    match saved with None => ⌜p = NULL_loc⌝%I | Some old => output p old None end.

  Definition count_result {E} (p : loc) (saved : option val) (out : api_result text E) : iProp Σ :=
    match saved with
    | None => ⌜p = NULL_loc⌝%I
    | Some _ => match out with
                | Returned s => number p (character_count s)
                | Raised _ => (p ↦|it_layout ssize_t|)%I
                end
    end.

  (* The token represents the PyMem deallocation permission. Actual bytes
     are held separately so clients can inspect them before returning both. *)
  Variable token : loc -> nat -> iProp Σ.

  Definition owned repr v data : iProp Σ :=
    (∃ p : loc, ⌜val_to_loc v = Some p ∧ p.2 ≠ 0 ∧ has_layout_loc p (it_layout (unit_type repr))⌝ ∗
      token p (length (units repr data)) ∗ p ↦ units repr data)%I.

  Definition free_api (api : loc) :=
    release_spec owned (projected_binding (λ v, Call (Val api) [Val v]) (λ _, tt)).

  Lemma free_consumer api :
    (□ ∀ p bytes, token p (length bytes) -∗ p ↦ bytes -∗ WP call_ptr api p {{ _, emp }}) -∗
    free_api api.
  Proof.
    iIntros "#Hfree !>" (repr v data) "Howned".
    iDestruct "Howned" as (p [Hv [Hnz _]]) "[Htoken Hbytes]".
    destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
    iApply ("Hfree" with "Htoken Hbytes").
  Qed.

  Lemma split_first v data :
    owned UCS4 v (terminated data) -∗
    ∃ p, ⌜val_to_loc v = Some p ∧ has_layout_loc p (it_layout u32)⌝ ∗
      p ↦ i2v (hd 0 data) u32 ∗ (p ↦ i2v (hd 0 data) u32 -∗ owned UCS4 v (terminated data)).
  Proof.
    iDestruct 1 as (p [Hv [Hnz Hp]]) "[Htoken Hbytes]".
    have Hprefix : ∃ tail, units UCS4 (terminated data) = i2v (hd 0 data) u32 ++ tail.
    { destruct data as [|c rest].
      - exists []. done.
      - exists (units UCS4 (terminated rest)). done. }
    destruct Hprefix as [tail Hprefix]. rewrite Hprefix heap_mapsto_app.
    iDestruct "Hbytes" as "[Hfirst Htail]". iExists p. iFrame "Hfirst".
    iSplit; first done. iIntros "Hfirst". iExists p. iSplit; first done.
    rewrite Hprefix heap_mapsto_app. iFrame.
  Qed.
End Storage.

Section WideText.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : wide_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable token : loc -> nat -> iProp Σ.

  Definition from_api api :=
    from_spec model runtime index_value source
      (object_binding owned_ref (λ a : loc * val, call_index api a.1 a.2)).

  Definition wide_api (api : loc) :=
    wide_spec model runtime (live_argument receiver) index_value target
      (caesium_binding (λ a : loc * loc * val, Call (Val api) [Val a.1.1; Val a.1.2; Val a.2])
        (λ v out, val_to_Z v ssize_t = Some (encode_result id (-1) out).1)).

  Definition ucs4_api (api : loc) :=
    ucs4_spec model runtime receiver index_value transfer_flag pointer_value target
      (projected_binding (λ a : loc * loc * val * val, Call (Val api)
        [Val a.1.1.1; Val a.1.1.2; Val a.1.2; Val a.2]) id).

  Definition copy_api (api : loc) :=
    ucs4_copy_spec model runtime receiver (owned token) (λ v, val_to_loc v = Some NULL_loc)
      (projected_binding (call_ptr api) id).

  Definition wide_copy_api (api : loc) :=
    wide_copy_spec model runtime (live_argument receiver) (owned token)
      (λ v, val_to_loc v = Some NULL_loc) count_slot count_result
      (projected_binding (λ a : loc * loc, call_pair api a.1 a.2) id).
End WideText.
