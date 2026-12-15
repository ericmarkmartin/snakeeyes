From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed BufferLayout BufferExports
  BufferAccess ParseArgs ParseUnits ParseStrings ParseViews.
From SnakeEyes.Iris Require Import Contract BufferAccess ParseUnits ParseViews.
From SnakeEyes.CAPI Require Import Reference AsciiConversion BufferAccess ParseArgs
  ParseUnits ParseProfile PointerCasts.
Local Open Scope string_scope.
Local Open Scope list_scope.

(* Each unit writes through a Py_buffer pointer. The pinned va_arg
   expressions retrieve different types in the y and w branches. *)
Inductive kind := Descriptor | Character | Untyped.
Definition signature a :=
  match a with
  | TextBuffer | OptionalBuffer => Descriptor
  | ReadBuffer => Character
  | WriteBuffer => Untyped
  end.

Definition spread (d : format * loc) := [d.2].
Definition shape kinds (ds : list (format * loc)) :=
  ((λ d, signature d.1) <$> ds) = kinds.
Definition formals (args : list formal) := ("args",false)::("fmt",false)::args.

Lemma spread_count ds : length (flat_map spread ds) = length ds.
Proof. by induction ds; simpl; [done|f_equal]. Qed.

Section Views.
  Context `{!refinedcG Σ} {W O B K T E : Type}.
  Variable m : view_model W O B K T E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable address : O -> loc.
  Variable start : B -> loc.
  Variable auxiliary : loc -> issued T O B -> iProp Σ.
  Variable ticket : T -> export_view O B -> iProp Σ.

  Definition empty_buffer p :=
    initialized owned (λ _ : unit, NULL_loc) (λ _ _, False%I)
      p NULL_loc None (byte_buffer tt 0 true 0).

  Definition text_buffer p x base bytes :=
    initialized owned start (λ _ _, False%I) p (address x) (Some x)
      (byte_buffer base (character_count bytes) true 0).

  Definition slot := view_slot view_space cleared_view empty_buffer text_buffer
    (view_fields address start auxiliary) ticket.

  Local Notation model := (buffers m).
  Local Notation input := (λ h t, live_argument receiver h (Some t)).

  Definition view_api kinds :=
    profile_api spread (shape kinds) model runtime input slot (length kinds).

  Lemma wp_forward_views kinds args client api :
    length kinds = length args -> passes (formals args) api ->
    fntbl_entry client (wrapper (formals args) api) -∗
    view_api kinds api -∗ view_api kinds client.
  Proof.
    iIntros (Hlen Hpass) "#Hfn #Hapi !>". iIntros (h f ds t us minimum fmt w Hok) "Hh Hf Hd Hw %Hs".
    iPoseProof ("Hapi" $! h f ds t us minimum fmt w with "[//] Hh Hf Hd Hw [//]") as "H".
    iApply (wp_wrapper (formals args) client api (h::f.1::flat_map spread ds)
      with "Hfn H"); first done.
    rewrite /shape in Hs. rewrite -Hs length_fmap in Hlen.
    simpl. by rewrite spread_count Hlen.
  Qed.

  Lemma wp_read api h f p t x fmt w :
    Indexed.contents (arrays (arguments (sources m))) TuplePayload w t = Some [x] ->
    matches_body [121;42] fmt ->
    view_api [Character] api -∗ input h t -∗ name f fmt -∗ view_space p -∗ runtime w None -∗
    WP Call (Val api) [Val h; Val f.1; Val p] {{ v, input h t ∗ name f fmt ∗
      ∃ r, ⌜val_to_Z v i32 = Some (encode_result (λ _, 1) 0 r).1⌝ ∗
        acquisition_post (exports (sources m)) runtime view_space
          (view_fields address start auxiliary) ticket p x 0 w r }}.
  Proof.
    iIntros (Ht Hfmt) "Hapi Ht Hfmt Hp Hw".
    iPoseProof (wp_single spread (shape [Character]) model runtime input slot
      api h f (ReadBuffer,p) t ReadBuffer x fmt w Ht Hfmt eq_refl
      with "Hapi Ht Hfmt [Hp] Hw") as "H"; first by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after [Hv Hstep]) "[[_ Hp] Hw]".
    apply (read_result m x w out after) in Hstep as (r & Hget & ->).
    iExists r. iSplit; first by destruct r.
    iExists after. by destruct r; iFrame.
  Qed.
End Views.
