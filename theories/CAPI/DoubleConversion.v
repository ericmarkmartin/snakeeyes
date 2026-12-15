From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Floating Memory
  AsciiConversion DoubleText DoubleConversion.
From SnakeEyes.Iris Require Import Contract DoubleConversion.
From SnakeEyes.CAPI Require Import Unary Reference Binding CString Floating Memory.
Require SnakeEyes.CAPI.AsciiConversion.

Definition args := (val * val * val)%type.
Definition arguments (a : args) r :=
  val_to_Z a.1.1 u8 = Some (code r) /\
  val_to_Z a.1.2 i32 = Some (precision r) /\
  val_to_Z a.2 i32 = Some (flags r).

Definition shortest_args := (i2v 114 u8, i2v 0 i32, i2v 0 i32).
Definition format_call (api : loc) (v : val) (a : args) (p : loc) :=
  Call (Val api) [Val v; Val a.1.1; Val a.1.2; Val a.2; Val p].

Section Storage.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* The parser always writes its end slot. The formatter may leave
     the caller's original classifier bytes untouched on failure. *)
  Definition classifier (p : loc) (old : option val) (written : option Z) : iProp Σ :=
    match old with
    | None => ⌜p = NULL_loc⌝%I
    | Some saved =>
        (⌜p.2 ≠ 0 ∧ has_layout_loc p (it_layout i32)⌝ ∗
          match written with
          | None => ⌜has_layout_val saved (it_layout i32)⌝ ∗ p ↦ saved
          | Some n => ∃ v, ⌜val_to_Z v i32 = Some n⌝ ∗ p ↦ v
          end)%I
    end.

  (* PyMem_Malloc can reserve more space than the terminated text.
     Retain the entire suffix and use the full extent on release. *)
  Definition output (v : val) (data : option text) : iProp Σ :=
    match data with
    | None => ⌜v = val_of_loc NULL_loc⌝%I
    | Some bytes =>
        (∃ p rest, ⌜v = val_of_loc p⌝ ∗ cstring p bytes ∗
          token MemDomain p (length bytes + 1 + length rest)%nat ∗
          (p +ₗ (length bytes + 1)%nat) ↦ rest)%I
    end.

  Definition release_entry (api : loc) : binding Σ val unit :=
    projected_binding (λ v, Call (Val api) [Val v]) (λ _, tt).

  Lemma free_output api :
    free_api token MemDomain api -∗ release_spec (output) (release_entry api).
  Proof.
    iIntros "#Hfree !>" (v [bytes|]) "H".
    - iDestruct "H" as (p rest ->) "(Hstring & Htoken & Htail)".
      iDestruct "Hstring" as (bs [Hnz [Heq Hnul]]) "Htext".
      set chars : val := (λ b, MByte b None) <$> (bs ++ [byte0]).
      have Hlen : length chars = (length bytes + 1)%nat.
      { by rewrite /chars length_fmap length_app -Heq length_fmap. }
      iApply (wp_free_block token MemDomain api p (chars ++ rest) with "Hfree").
      rewrite /owned_block length_app heap_mapsto_app Hlen. by iFrame.
    - iDestruct "H" as %->. by iApply (wp_free_null with "Hfree").
  Qed.
End Storage.

Section Conversion.
  Context `{!refinedcG Σ} {W O E D : Type}.
  Variable m : conversion W O E D.
  Variable runtime : W -> option E -> iProp Σ.
  Variable errno : Z -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable decode : val -> option D.
  Let fm := floats m.

  Definition parse_entry (api : loc) :
      binding Σ (loc * Qp * option loc * loc) (api_result D E) :=
    caesium_binding (λ a : loc * Qp * option loc * loc,
      Call (Val api) [Val a.1.1.1; Val (default NULL_loc a.1.2); Val a.2])
      (λ v out, represents decode v (encode_result id (minus_one fm) out).1).

  Definition parse_api api :=
    Iris.DoubleConversion.parse_spec m runtime errno AsciiConversion.name AsciiConversion.slot
      AsciiConversion.written (live_argument receiver) (parse_entry api).

  Lemma wp_cursor api p a input old w :
    parse_api api -∗ AsciiConversion.name p input -∗ AsciiConversion.slot a -∗
    errno old -∗ runtime w None -∗
    WP Call (Val api) [Val p.1; Val a; Val NULL_loc] {{ v,
      ∃ out pos final after,
        ⌜represents decode v (encode_result id (minus_one fm) out).1⌝ ∗
        ⌜parse m true None input w out pos after ∧ (pos <= length input)%nat⌝ ∗
        AsciiConversion.name p input ∗ AsciiConversion.written a p pos ∗
        errno final ∗ runtime after (pending out) }}.
  Proof.
    iIntros "Hapi Hp Ha Herr Hw".
    iPoseProof (run_cursor m runtime errno AsciiConversion.name AsciiConversion.slot
      AsciiConversion.written (live_argument receiver) (parse_entry api)
      p a NULL_loc input old w with "Hapi Hp Ha [] Herr Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hv pos final after Hparse) "(Hp & Ha & _ & Herr & Hw)".
    iExists out, pos, final, after. by iFrame.
  Qed.

  (* A known payload rules out invoking __float__ and the error path.
     No comparison of floating-point values is needed. *)
  Lemma wp_payload api h x d w :
    float_payload fm w x = Some d ->
    extract_spec fm runtime receiver decode FloatValue api -∗ receiver h x -∗ runtime w None -∗
    WP call_ptr api h {{ v, ⌜represents decode v d⌝ ∗ receiver h x ∗ runtime w None }}.
  Proof.
    iIntros (Hx) "#Hapi Hh Hw".
    iApply (wp_wand with "(Hapi Hh Hw)"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hout) "H".
    unfold extract, as_double in Hout. rewrite Hx in Hout. by destruct Hout as [-> ->].
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition format_entry api : binding Σ (val * args * loc) val :=
    projected_binding (λ a : val * args * loc, format_call api a.1.1 a.1.2 a.2) id.

  Definition format_api api :=
    format_spec m runtime errno (represents decode) arguments classifier (output token)
      (format_entry api).

  Definition classification_post p d prev w :=
    discarded m runtime errno classifier p d shortest prev w.

  Lemma wp_classification api free v p d prev old w :
    represents decode v d ->
    format_api api -∗ free_api token MemDomain free -∗
    classifier p prev None -∗ errno old -∗ runtime w None -∗
    WP format_call api v shortest_args p {{ z,
      WP Call (Val free) [Val z] {{ _, classification_post p d prev w }} }}.
  Proof.
    iIntros (Hv) "Hapi Hfree Hp Herr Hw".
    iDestruct (free_output token free with "Hfree") as "Hfree".
    iApply (run_discard m runtime errno (represents decode) arguments classifier (output token)
      (format_entry api) (release_entry free) v shortest_args p d shortest prev old w Hv
      with "Hapi Hfree Hp Herr Hw"); [done|].
    unfold supported, shortest. simpl. lia.
  Qed.
End Conversion.
