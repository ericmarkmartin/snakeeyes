From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects BufferLayout BufferExports BufferAccess.
From SnakeEyes.Iris Require Import Ownership BufferExports BufferAccess.
From SnakeEyes.CAPI Require Import Reference BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import ReferenceCounts BufferStorage BufferRegistration.

Section Fields.
  Context `{!refinedcG Σ} {T Id B : Type}.
  Variable format : loc -> list Z -> iProp Σ.

  (* The exporter can carry metadata supplied by FillInfo into a
     registered descriptor, including the two possible inline arrays. *)
  Definition installed_fields (p : loc) (i : issued T Id B) : iProp Σ :=
    let b := contents i in let g := BufferAccess.layout b in
    (format_field format (p +ₗ 40) (format_bytes b) ∗
     inline_array (p +ₗ 48) (p +ₗ 16) (byte_count g) (shape g) ∗
     inline_array (p +ₗ 56) (p +ₗ 24) (item_bytes g) (strides g) ∗
     array_field (p +ₗ 64) (suboffsets g) ∗ pointer_cell (p +ₗ 72) NULL_loc)%I.

  Lemma array_space p xs : array_field p xs -∗ p ↦|void*|.
  Proof.
    destruct xs.
    - iIntros "H". iDestruct "H" as (q _) "[Hcell _]". by iApply (cell_space with "Hcell").
    - iApply cell_space.
  Qed.

  Lemma inline_space p q n xs : inline_array p q n xs -∗ p ↦|void*|.
  Proof.
    iIntros "[Harray|[_ Hcell]]".
    - by iApply (array_space with "Harray").
    - by iApply (cell_space with "Hcell").
  Qed.

  Lemma format_space p bytes : format_field format p bytes -∗ p ↦|void*|.
  Proof.
    destruct bytes.
    - iIntros "H". iDestruct "H" as (q _) "[Hcell _]". by iApply (cell_space with "Hcell").
    - iApply cell_space.
  Qed.

  Lemma installed_suffix : ⊢ □ ∀ p i, installed_fields p i -∗ view_suffix p.
  Proof.
    iIntros "!>" (p i) "(Hformat & Hshape & Hstrides & Hsub & Hint)".
    iPoseProof (format_space with "Hformat") as "Hformat".
    iPoseProof (inline_space with "Hshape") as "Hshape".
    iPoseProof (inline_space with "Hstrides") as "Hstrides".
    iPoseProof (array_space with "Hsub") as "Hsub".
    iPoseProof (cell_space with "Hint") as "Hint".
    rewrite !block_layout /view_suffix /=.
    rewrite (split_block _ 40 8 ltac:(lia)) shift_loc_assoc /=.
    rewrite (split_block _ 32 8 ltac:(lia)) shift_loc_assoc /=.
    rewrite (split_block _ 24 8 ltac:(lia)) shift_loc_assoc /=.
    rewrite (split_block _ 16 8 ltac:(lia)) shift_loc_assoc /=.
    iDestruct "Hformat" as "[_ Hformat]". iDestruct "Hshape" as "[_ Hshape]".
    iDestruct "Hstrides" as "[_ Hstrides]". iDestruct "Hsub" as "[_ Hsub]".
    iDestruct "Hint" as "[_ Hint]". by iFrame.
  Qed.
End Fields.

Section Install.
  Context {B E : Type}
    `{Countable Id, Countable T, !objectsG Σ Id, !refinedcG Σ,
      !ghost_mapG Σ T (export_view Id B)}.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable start : B -> loc.
  Variable format : loc -> list Z -> iProp Σ.

  Local Notation owned := (counted_owned γ ptr).
  Local Notation ticket := (export_ticket γ κ).
  Local Notation fields := (view_fields ptr start (installed_fields format)).

  Lemma install_descriptor p h (x : Id) b (t : T) table :
    table !! t = None ->
    initialized owned start format p h (Some x) b -∗
    export_table κ table ==∗
    export_table κ (<[t := registration (Issued t x b)]> table) ∗
    active fields ticket p (Issued t x b).
  Proof.
    iIntros (Hfresh)
      "[(#Hp & Hbuf & Hlen & Hitem & Hdim & Hshape & Hsteps & Hsub)
        [Howner [[%Hnz [%Heq Hroot]] [Hro [Hformat Hint]]]]] Htable".
    subst h.
    iMod (register_export γ κ table t (registration (Issued t x b)) Hfresh
      with "Htable Hroot") as "[Htable Hticket]".
    iModIntro. iFrame "Htable Hticket".
    rewrite /view_fields /installed_fields /=. by iFrame "Hp ∗".
  Qed.

  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Local Notation state := (registered_runtime (T:=T) (B:=B) γ κ ptr outside rest).

  (* The owner reference is moved directly to a fresh export ticket.
     Registration incurs no second INCREF. *)
  Lemma register_filled `{!Infinite T} p h x b w err :
    initialized owned start format p h (Some x) b -∗ state w err ==∗
    state w err ∗ ∃ t : T, active fields ticket p (Issued t x b).
  Proof.
    iIntros "Hinit Hw".
    iDestruct "Hw" as (roots) "(Hstore & Hcounts & Hupper & Htable & Hrest)".
    iDestruct "Htable" as (table) "Htable".
    set t := fresh (dom table : gset T).
    have Hfresh : table !! t = None by apply not_elem_of_dom; apply is_fresh.
    iMod (install_descriptor _ _ _ _ t table Hfresh with "Hinit Htable")
      as "[Htable Hactive]".
    iModIntro. iSplitR "Hactive".
    - iExists roots. iFrame "Hstore Hcounts Hupper Hrest". iExists _. done.
    - by iExists t.
  Qed.
End Install.
