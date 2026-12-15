From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects BufferExports BufferAccess.
From SnakeEyes.Iris Require Import Contract Ownership BufferExports BufferAccess.
From SnakeEyes.CAPI Require Import Ssize BufferAccess.
From SnakeEyes.CPython Require Import ReferenceCounts BufferRegistration BufferInstall.

(* A slot using FillInfo directly returns the error unchanged or
   exports exactly the descriptor that was filled, with a fresh ticket. *)
Definition filled_export {W O B T E} (fail : buffer_error -> W -> E -> W -> Prop)
    (x : O) (base : B) n readonly flags : effect W (issued T O B) E :=
  λ w out after,
    match out with
    | Returned i => fill_info fail readonly flags w (Returned tt) after /\
        i = Issued (ticket_id i) x (byte_buffer base n readonly flags)
    | Raised e => fill_info fail readonly flags w (Raised e) after
    end.

Section Export.
  Context {B K E : Type}
    `{Countable Id, Countable T, !Infinite T, !objectsG Σ Id, !refinedcG Σ,
      !ghost_mapG Σ T (export_view Id B)}.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Variable m : access_model (object_heap Id) Id B K T E.
  Variable start : B -> loc.
  Variable format : loc -> list Z -> iProp Σ.
  Local Notation runtime := (registered_runtime (T:=T) (B:=B) γ κ ptr outside rest).
  Local Notation receiver := (counted_receiver γ ptr).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation fields := (view_fields ptr start (installed_fields format)).
  Local Notation ticket := (export_ticket γ κ).

  Definition export_post h p x base n readonly flags w r : iProp Σ :=
    (∃ out after,
      ⌜filled_export (buffer_failure m) x base n readonly flags w out after ∧
        val_to_Z r i32 = Some (encode_result (λ _, 0%Z) (-1) out).1⌝ ∗
      receiver h x ∗ runtime after (pending_error out) ∗
      match out with
      | Returned i => ⌜satisfies flags (contents i)⌝ ∗ active fields ticket p i
      | Raised _ => view_space p
      end)%I.

  Theorem wp_fill_and_register api p h len ro v x base n readonly flags w :
    h.2 ≠ 0 -> index_value len n -> (0 <= n)%Z ->
    val_to_Z ro i32 = Some (bool_to_Z readonly) -> val_to_Z v i32 = Some flags ->
    fill_info_api m runtime receiver owned start format api -∗
    receiver h x -∗ view_space p -∗ runtime w None -∗
    WP fill_info_call api (p,h,start base,len,ro,v)
      {{ r, export_post h p x base n readonly flags w r }}.
  Proof.
    iIntros (Hnz Hn Hlen Hro Hv) "#Hfill Hh Hspace Hw".
    iPoseProof ("Hfill" $! p h (start base) len ro v (Some x) base n readonly flags w
      with "[] [Hh] Hspace Hw") as "Hcall"; first by iPureIntro.
    { by iFrame. }
    iApply wp_fupd. iApply (wp_wand with "Hcall"). iIntros (r) "Hresult".
    iDestruct "Hresult" as (out Hr) "[[_ Hh] Hresult]".
    iDestruct "Hresult" as (after Hout) "[Hw Hinit]".
    destruct out as [[]|e].
    - iMod (register_filled with "Hinit Hw") as "[Hw Hactive]".
      iDestruct "Hactive" as (t) "Hactive". iModIntro.
      iExists (Returned (Issued t x (byte_buffer base n readonly flags))), after.
      iFrame "Hh Hw Hactive". iSplit; first done.
      iPureIntro. apply byte_layout; first done. apply fill_success in Hout. tauto.
    - iModIntro. iExists (Raised e), after. by iFrame.
  Qed.
End Export.
