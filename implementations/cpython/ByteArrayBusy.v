From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects BufferExports BufferAccess.
From SnakeEyes.Iris Require Import Contract Ownership BufferExports BufferAccess.
From SnakeEyes.CAPI Require Import Unary BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import BufferProviderCount UnicodeSized ByteArrayViewCode
  ByteArrayExports ByteArrayGuard ByteArrayHeap ByteArrayRuntime.

Local Open Scope Z_scope.

Section Active.
  Context {E : Type}
    `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ loc (export_view Id loc)}.
  Variable d : bytearray_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Variable fmt : loc.
  Local Notation runtime := (array_runtime d γ κ ptr outside rest fmt).

  (* A registered descriptor is enough to rule out a resize. At the
     diagnostic boundary both the descriptor and the complete runtime are
     available again. An exception hook may therefore inspect this row. *)
  Theorem wp_array_busy api exc busy set p i w err (Φ : val -> iProp Σ) :
    fntbl_entry api (impl__canresize exc busy set) -∗
    active (view_fields ptr id (array_auxiliary d)) (export_ticket γ κ) p i -∗
    runtime w err -∗
    (active (view_fields ptr id (array_auxiliary d)) (export_ticket γ κ) p i -∗
      runtime w err -∗ WP text_set set exc busy {{ _, Φ (i2v 0 i32) }}) -∗
    WP call_ptr api (ptr (provider i)) {{ Φ }}.
  Proof.
    iIntros "Hfn Hactive Hw Hnext".
    iDestruct (known_array_owner with "Hactive Hw") as %(Hx & Hlive & _).
    iDestruct "Hactive" as "[Hfields Hticket]".
    iDestruct "Hw" as (roots) "(Hstore & Hlow & Hhigh & Hstate)".
    iDestruct "Hstate" as (table) "(Hmap & Hreg & Hslots & Hrows & Hrest)".
    iDestruct (ticket_active with "Hmap Hticket") as %Hexport.
    apply provider_count_active in Hexport.
    iDestruct (open_array_row _ _ _ _ _ Hx Hlive with "Hrows") as "(Hmeta & Hcount & Hclose)".
    iApply (wp__canresize with "Hfn Hcount"). iIntros "Hcount".
    rewrite decide_True; last by apply Z.lt_gt.
    iApply ("Hnext" with "[$Hfields $Hticket]").
    iExists roots. iFrame "Hstore Hlow Hhigh". iExists table. iFrame "Hmap Hreg Hslots Hrest".
    iApply ("Hclose" with "[] Hmeta Hcount"). by iPureIntro; split.
  Qed.
End Active.
