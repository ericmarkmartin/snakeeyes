From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Objects BufferExports.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import GCTrackFrame NoMemoryGuard ReserveState ReserveHeap InitReserve
  ByteArrayHeap ByteArrayAcquire ByteArrayNewFrame ByteArrayNewHeader ByteArrayNewReserve
  ByteArrayCopyTable ByteArrayConcatFrame ByteArrayConcat ByteArrayConcatReserve
  ByteArrayConcatBuffer ByteArrayConcatPair ByteArrayConcatKnown.
Require SnakeEyes.Examples.StringMutation.Code.

Local Open Scope Z_scope.

Section Linked.
  Context `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ loc (export_view Id loc)}.
  Variable d : bytearray_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable f : array_get_link.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable env : oom_env.
  Variable c : track_env.
  Variable pool : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap env c pool t interp cls mt).
  Local Notation result := (ac_result token env c pool t interp cls mt).
  Local Notation state := (ac_state d γ κ ptr outside f).
  Local Notation owner := (ac_owner d γ ptr).
  Local Notation bytes := (ac_bytes d).
  Local Notation restored := (ac_restored d γ κ ptr outside f).
  Implicit Types (xs ys : list byte) (i j : Qp).

  Definition ac_services e a r u :=
    (⌜array_rt a = reserve_runtime pool ∧ ac_copy e = an_copy a ∧ ac_oom e = an_oom a⌝ ∗
      ac_buffer_code d f e ∗ array_tables token a (ac_from e) r u ∗
      recovery_entries env c pool (an_oom a))%I.

  Theorem wp_array_concat_views client api e a r u h k x y i j xs ys w pool_state C :
    array_length d x = Z.of_nat (length xs) -> array_length d y = Z.of_nat (length ys) ->
    fntbl_entry client (Code.impl_client_array_concat api) -∗
    fntbl_entry api (ac_body e) -∗ ac_services e a r u -∗
    ac_holders d γ ptr h k x y C -∗ state w -∗ bytes x i xs -∗ bytes y j ys -∗
    array_inventory a r -∗ heap pool_state None -∗
    WP call_pair client h k {{ result a r (restored w x y i j xs ys C) pool_state xs ys }}.
  Proof.
    iIntros (Hn Hm) "Hclient Hfn ([%Hrt [%Hcopy %Hoom]] & Hio & Htables & Hoom)
      Howners Hw Hxs Hys Hclass Hpool".
    iPoseProof (read_array_tables with "Htables") as "Hcalls".
    iApply (wp_client_array_concat token with "Hclient Hfn"). iIntros (s) "Hleft Hright".
    iApply (ac_known with "Hio Howners Hw Hxs Hys Hleft Hright"); [done|done|].
    iIntros "Hviews".
    by iApply (ac_reserve_both with "Hcalls Hoom Hclass Hpool Hviews").
  Qed.

  Theorem wp_array_concat_pair client api e a r u h k x y i j xs ys w pool_state :
    array_length d x = Z.of_nat (length xs) -> array_length d y = Z.of_nat (length ys) ->
    fntbl_entry client (Code.impl_client_array_concat api) -∗
    fntbl_entry api (ac_body e) -∗ ac_services e a r u -∗
    owner h x -∗ owner k y -∗ state w -∗ bytes x i xs -∗ bytes y j ys -∗
    array_inventory a r -∗ heap pool_state None -∗
    WP call_pair client h k {{ result a r (restored w x y i j xs ys (owner h x ∗ owner k y))
      pool_state xs ys }}.
  Proof.
    iIntros (Hn Hm) "Hclient Hfn Hservices Hh Hk Hw Hxs Hys Hclass Hpool".
    iPoseProof (ac_two_owners with "Hh Hk") as "Howners".
    by iApply (wp_array_concat_views with "Hclient Hfn Hservices Howners Hw Hxs Hys Hclass Hpool").
  Qed.

  Theorem wp_array_self_concat client api e a r u h x i xs w pool_state :
    array_length d x = Z.of_nat (length xs) ->
    fntbl_entry client (Code.impl_client_array_concat api) -∗
    fntbl_entry api (ac_body e) -∗ ac_services e a r u -∗
    owner h x -∗ state w -∗ bytes x i xs -∗ array_inventory a r -∗ heap pool_state None -∗
    WP call_pair client h h {{ result a r (owner h x ∗ state w ∗ bytes x i xs) pool_state xs xs }}.
  Proof.
    iIntros (Hn) "Hclient Hfn Hservices Hh Hw Hxs Hclass Hpool".
    iPoseProof (ac_one_owner with "Hh") as "Howners".
    iDestruct "Hxs" as "[Hxs Hys]".
    iPoseProof (wp_array_concat_views client api e a r u h h x x (i/2)%Qp (i/2)%Qp xs xs w
      pool_state _ Hn Hn with "Hclient Hfn Hservices Howners Hw Hxs Hys Hclass Hpool") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "((Hh & Hw & Hxs & Hys) & Hclass & Hout)".
    iFrame "Hh Hw Hclass Hout". by iSplitL "Hxs".
  Qed.
End Linked.
