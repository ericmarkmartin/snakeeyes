From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Memory Indexed ParseArgs ParseUnits ParseEncoded.
From SnakeEyes.Iris Require Import Contract ParseUnits ParseEncoded.
From SnakeEyes.CAPI Require Import Unary Forward Binding Reference CString AsciiConversion
  Memory ParseArgs ParseUnits ParseProfile.
Require SnakeEyes.CAPI.Ssize SnakeEyes.CAPI.StringBuffers.
Local Open Scope list_scope.

(* Keep the old bytes even when they are not initialized. For a
   caller-supplied block, the advertised capacity may be smaller than
   the owned extent. A copy preserves the suffix beyond its terminator. *)
Record output := Output {
  requested : format;
  codec_name : input;
  pointer : loc;
  previous : val;
  size_cell : option (loc * val);
  block : option (loc * val)
}.

Definition actual d := match size_cell d with None => false | Some _ => true end.
Definition shape counts (ds : list output) := (actual <$> ds) = counts.
Definition spread d := (codec_name d).1 :: pointer d ::
  match size_cell d with None => [] | Some (q,_) => [q] end.

Fixpoint width (counts : list bool) :=
  match counts with
  | [] => 0%nat
  | b::rest => ((if b then 3 else 2) + width rest)%nat
  end.

Lemma arguments_width counts ds : shape counts ds -> length (flat_map spread ds) = width counts.
Proof.
  intros <-. induction ds as [|[a c p v [[q n]|] b] ds IH]; simpl; by rewrite ?IH.
Qed.

Definition replace_prefix (old : val) (bs : list byte) :=
  let bytes := StringBuffers.terminated bs in bytes ++ drop (length bytes) old.

Lemma replacement_suffix old bs :
  let n := length (StringBuffers.terminated bs) in
  (n <= length old)%nat ->
  length (replace_prefix old bs) = length old /\
  take n (replace_prefix old bs) = StringBuffers.terminated bs /\
  drop n (replace_prefix old bs) = drop n old.
Proof.
  intros n Hle. rewrite /replace_prefix /n length_app length_drop take_app_length drop_app_length.
  split; last done. unfold n in Hle. lia.
Qed.

Definition ready d :=
  counted (target (requested d)) = actual d /\
  match target (requested d),block d,size_cell d with
  | Terminated,None,None => True
  | Allocate,None,Some _ => previous d = val_of_loc NULL_loc
  | Supplied n,Some (q,old),Some (_,capacity) =>
      q.2 ≠ 0 /\ previous d = val_of_loc q /\ (n <= length old)%nat /\
      Ssize.index_value capacity (Z.of_nat n)
  | _,_,_ => False
  end.

Section Cells.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition count_cell d written :=
    match size_cell d with
    | None => emp%I
    | Some (q,v) => Ssize.output q v written
    end.

  Definition unchanged d :=
    (cell (pointer d) (previous d) ∗ count_cell d None ∗
      match block d with None => emp | Some (q,old) => q ↦ old end)%I.

  Definition allocated d data :=
    (∃ p bs, ⌜p.2 ≠ 0 ∧ byte_val <$> bs = data⌝ ∗ cell (pointer d) (val_of_loc p) ∗
       owned_block token MemDomain p (StringBuffers.terminated bs))%I.

  Definition reused d data :=
    match block d with
    | None => False%I
    | Some (q,old) =>
        (∃ bs, ⌜byte_val <$> bs = data ∧ (length bs < length old)%nat⌝ ∗
          cell (pointer d) (val_of_loc q) ∗ q ↦ replace_prefix old bs)%I
    end.

  Definition produced d data :=
    (count_cell d (Some (character_count data)) ∗
      if ParseEncoded.fresh (target (requested d)) then allocated d data else reused d data)%I.

  Definition outputs_at d (s : cell_state write) :=
    match s with
    | Unchanged | Refused => unchanged d
    | Stored (Placed data) => produced d data
    | Stored Cleared => (⌜ParseEncoded.fresh (target (requested d)) = true⌝ ∗
        cell (pointer d) (val_of_loc NULL_loc) ∗ count_cell d None)%I
    | Disposed (Placed data) => (⌜ParseEncoded.fresh (target (requested d)) = true⌝ ∗
        cell (pointer d) (val_of_loc NULL_loc) ∗ count_cell d (Some (character_count data)))%I
    | Disposed Cleared => False%I
    end.

  Definition encoded_cells d s :=
    (⌜ready d⌝ ∗ optional_cstring_fraction (codec_name d) (encoding (requested d)) ∗
      outputs_at d s)%I.
  Definition encoded_slot := Iris.ParseEncoded.slot requested encoded_cells.

  Definition clear_entry api :=
    projected_binding (λ d, call_ptr api (pointer d)) (λ _,tt).

  (* One proof of this small C function supplies cleanup for both es
     and et and for both forms of allocated output. *)
  Definition clear_spec api :=
    (□ ∀ p q bytes, ⌜q.2 ≠ 0⌝ -∗ cell p (val_of_loc q) -∗
      owned_block token MemDomain q (StringBuffers.terminated bytes) -∗
      WP call_ptr api p {{ _, cell p (val_of_loc NULL_loc) }})%I.

  Lemma implement_undo api :
    clear_spec api -∗ undo_spec requested encoded_cells (clear_entry api).
  Proof.
    iIntros "#Hclear !>" (d data Hfresh) "(%Hready & Hcodec & H)".
    rewrite /outputs_at /produced Hfresh.
    iDestruct "H" as "[Hn H]". iDestruct "H" as (q bytes [Hq _]) "[Hp Hb]".
    iApply (wp_wand with "(Hclear [//] Hp Hb)"). iIntros (_) "Hp".
    rewrite /encoded_cells /outputs_at. by iFrame.
  Qed.
End Cells.

Section Parser.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : encoding_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Local Notation input := (λ h t, live_argument receiver h (Some t)).

  Definition encoding_api counts :=
    profile_api spread (shape counts) (encoded m) runtime input (encoded_slot token) (length counts).

  Lemma wp_forward_encoded counts (names : list var_name) client api :
    width counts = length names -> forwards (parser_params names) api ->
    fntbl_entry client (forwarder (parser_params names) api) -∗
    encoding_api counts api -∗ encoding_api counts client.
  Proof.
    iIntros (Hlen Hforward) "Hfn Hapi". iApply (wp_profile with "Hfn Hapi"); last done.
    intros ds _ Hs. by rewrite (arguments_width _ _ Hs).
  Qed.

  (* A counted call with a freshly initialized NULL pointer either
     returns a Mem-domain block and the byte count, or keeps both slots
     available without imposing any initialization on the count. *)
  Definition allocated_post h f c p n t x a fmt w (v : val) :=
    (input h t ∗ name f fmt ∗ optional_cstring_fraction c (encoding a) ∗
      ∃ out after, ⌜val_to_Z v i32 = Some (encode_result (λ _, 1) 0 out).1 ∧
        convert m a x w out after⌝ ∗ runtime after (unit_error out) ∗
        match out with
        | Returned (Placed data,true) =>
            Ssize.number n (character_count data) ∗
            ∃ q bs, ⌜q.2 ≠ 0 ∧ byte_val <$> bs = data⌝ ∗ cell p (val_of_loc q) ∗
              owned_block token MemDomain q (StringBuffers.terminated bs)
        | Returned _ => False
        | Raised _ => cell p (val_of_loc NULL_loc) ∗ n ↦|it_layout ssize_t|
        end)%I.

  Lemma wp_allocate api h f c p n t x a fmt w :
    target a = Allocate ->
    contents (arrays (arguments m)) TuplePayload w t = Some [x] ->
    matches_body (spelling a) fmt ->
    encoding_api [true] api -∗ input h t -∗ name f fmt -∗
    optional_cstring_fraction c (encoding a) -∗ cell p (val_of_loc NULL_loc) -∗
    n ↦|it_layout ssize_t| -∗ runtime w None -∗
    WP Call (Val api) [Val h; Val f.1; Val c.1; Val p; Val n]
      {{ allocated_post h f c p n t x a fmt w }}.
  Proof.
    iIntros (Hmode Ht Hfmt) "Hapi Hh Hfmt Hcodec Hp Hn Hw".
    iDestruct "Hn" as (old Hold Hn) "Hn".
    iPoseProof (wp_single spread (shape [true]) (encoded m) runtime input (encoded_slot token)
      api h f (Output a c p (val_of_loc NULL_loc) (Some (n,old)) None)
      t a x fmt w Ht Hfmt eq_refl with "Hapi Hh Hfmt [Hcodec Hp Hn] Hw") as "H".
    { rewrite /encoded_slot /Iris.ParseEncoded.slot /encoded_cells /ready /unchanged /count_cell /= Hmode.
      by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after [Hv Hstep]) "[[_ (_ & Hcodec & Hd)] Hw]".
    iFrame "Hcodec". iExists out,after. iFrame "Hw". iSplit; first done.
    destruct out as [[y b]|[y e]].
    - apply successful_copy in Hstep as (tmp & data & mid & -> & -> & _).
      rewrite Hmode /outputs_at /produced /= Hmode. iExact "Hd".
    - apply failed_copy in Hstep as [->|[-> _]].
      + iDestruct "Hd" as "($ & Hn & _)". by iApply (Ssize.output_layout with "Hn").
      + iDestruct "Hd" as "(_ & $ & Hn)". by iApply (Ssize.output_layout with "Hn").
  Qed.
End Parser.
