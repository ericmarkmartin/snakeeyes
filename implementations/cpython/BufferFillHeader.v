From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferAccess.
From SnakeEyes.CAPI Require Import Unary Stack Ssize Reference BufferLayout BufferAccess TypeSpec.
From SnakeEyes.CPython Require Import Fields BufferCode BufferStorage BufferFlags
  BufferFillFrame BufferFillSpace BufferFillOwner.

Local Open Scope string_scope.

(* Keep the unused continuation out of expression reduction. The
   nested CPython field stores otherwise unfold a large term at every step. *)
Local Tactic Notation "focus_store" ident(id) :=
  lazymatch goal with
  | |- context [lang.Assign _ _ _ _ ?rest] => set id := rest
  end.

Section Header.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable format : loc -> list Z -> iProp Σ.

  Definition filled_header p h q n ro request : iProp Σ :=
    (pointer_cell (p +ₗ 8) h ∗ pointer_cell p q ∗ number (p +ₗ 16) n ∗
     integer_field (p +ₗ 32) i32 (bool_to_Z ro) ∗ number (p +ₗ 24) 1 ∗
     format_field format (p +ₗ 40) (if need_format request then Some [66%Z] else None))%I.

  Definition array_storage p : iProp Σ :=
    ((p +ₗ 36) ↦|it_layout i32| ∗ (p +ₗ 48) ↦|void*| ∗ (p +ₗ 56) ↦|void*| ∗
     (p +ₗ 64) ↦|void*| ∗ (p +ₗ 72) ↦|void*|)%I.

  Lemma wps_select_format env frame p flags request w Φ :
    fill_layout frame -> int_value flags request ->
    byte_format runtime format (fill_fmt env) -∗ runtime w None -∗
    loc_in_bounds p 80 -∗ fill_view frame ↦ val_of_loc p -∗ fill_flags frame ↦ flags -∗
    pointer_cell (p +ₗ 40) NULL_loc -∗
    (fill_view frame ↦ val_of_loc p -∗ fill_flags frame ↦ flags -∗ runtime w None -∗
       format_field format (p +ₗ 40) (if need_format request then Some [66%Z] else None) -∗
       WPs Goto "#3" {{ fill_blocks env frame, Φ }}) -∗
    WPs (if{IntOp i32, Some "#3"}: (flag_mask (fill_flags frame) (Val (i2v 4 i32)))
      then Goto "#10" else Goto "#11") {{ fill_blocks env frame, Φ }}.
  Proof.
    iIntros ((Ha & _ & _ & _ & _ & Hf) Hv) "#Hfmt Hw #Hp Ha Hf Hcell Hnext".
    wps_bind. iApply (read_request_bit _ _ _ 2 Hf Hv ltac:(done) ltac:(done) with "Hf").
    iIntros (u Hu) "Hf". iApply (wps_if _ _ _ _ _ _ _ _ Hu).
    rewrite /need_format. destruct (Z.testbit request 2); fill_jump.
    - iPoseProof (cell_space with "Hcell") as "Hcell". rewrite /AddrOf.
      iApply (wps_write_pointer _ _ _ _ "format" (p +ₗ 40) _ (fill_fmt env) _ Ha
        with "Hp Ha Hcell"); [by eexists|done|apply val_to_of_loc|].
      iIntros "Ha Hcell". iDestruct ("Hfmt" with "Hw") as "(%Hnz & Hbytes & Hw)".
      iApply ("Hnext" with "Ha Hf Hw"). iExists (fill_fmt env). by iFrame.
    - by iApply ("Hnext" with "Ha Hf Hw Hcell").
  Qed.

  Lemma wps_fill_header env frame p h q len ro flags n readonly request obj w Φ :
    fill_layout frame -> index_value len n -> int_value ro (bool_to_Z readonly) -> int_value flags request ->
    owner_clone runtime receiver owned (fill_retain env) -∗ byte_format runtime format (fill_fmt env) -∗
    fill_stack frame p h q len ro flags -∗ live_argument receiver h obj -∗ runtime w None -∗
    loc_in_bounds p 80 -∗ fill_storage p -∗
    (fill_stack frame p h q len ro flags -∗ live_argument receiver h obj -∗
      live_argument owned h obj -∗ runtime w None -∗
      filled_header p h q n readonly request -∗ array_storage p -∗ WPs Goto "#3" {{ fill_blocks env frame, Φ }}) -∗
    WPs Goto "#2" {{ fill_blocks env frame, Φ }}.
  Proof.
    iIntros (Hl Hn Hro Hv) "#Hretain #Hfmt (Ha & Hb & Hc & Hd & He & Hf) Hobj Hw #Hp
      (Howner & Hbuf & Hlen & Hreadonly & Hitem & Hformat & Hrest) Hnext".
    pose proof Hl as (Ha & Hb & Hc & Hd & He & Hf).
    fill_jump. focus_store tail. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local _ h Hb) as "#Hlocal". iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Hb"). iIntros "Hb". iApply (wp_wand with "(Hretain Hobj Hw)").
    iIntros (u) "(-> & Hobj & Howned & Hw)".
    iApply (wps_write_pointer _ _ _ _ "obj" (p +ₗ 8) _ h _ Ha with "Hp Ha Howner");
      [by eexists|done|apply val_to_of_loc|]. iIntros "Ha Howner". subst tail. focus_store tail.
    wps_bind. iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iApply (wps_write_pointer _ _ _ _ "buf" p _ q _ Ha with "Hp Ha Hbuf");
      [by eexists|by change ((p +ₗ 0) = p); rewrite shift_loc_0|apply val_to_of_loc|]. iIntros "Ha Hbuf". subst tail. focus_store tail.
    wps_bind. iApply (wp_int_local _ _ _ _ _ Hd Hn with "Hd"). iIntros "Hd".
    iApply (wps_write_size _ _ _ _ "len" (p +ₗ 16) _ _ _ Ha ltac:(by eexists) ltac:(done) Hn with "Hp Ha Hlen").
    iIntros "Ha Hlen". subst tail. focus_store tail. wps_bind.
    iApply (wp_int_local _ _ _ _ _ He Hro with "He"). iIntros "He".
    iApply (wps_write_int _ _ _ _ "readonly" (p +ₗ 32) _ _ _ Ha ltac:(by eexists) ltac:(done) Hro with "Hp Ha Hreadonly").
    iIntros "Ha Hreadonly". subst tail. focus_store tail. wps_bind.
    iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wps_write_size _ _ _ _ "itemsize" (p +ₗ 24) _ 1 _ Ha
      with "Hp Ha Hitem"); [by eexists|done|done|]. iIntros "Ha Hitem". subst tail.
    iApply (wps_write_pointer _ _ _ _ "format" (p +ₗ 40) _ NULL_loc _ Ha
      with "Hp Ha Hformat"); [by eexists|done|apply val_to_of_loc|]. iIntros "Ha Hformat".
    iApply (wps_select_format _ _ _ _ _ _ _ Hl Hv with "Hfmt Hw Hp Ha Hf Hformat").
    iIntros "Ha Hf Hw Hformat".
    by iApply ("Hnext" with "[$Ha $Hb $Hc $Hd $He $Hf] Hobj Howned Hw
      [$Howner $Hbuf $Hlen $Hreadonly $Hitem $Hformat] Hrest").
  Qed.
End Header.
