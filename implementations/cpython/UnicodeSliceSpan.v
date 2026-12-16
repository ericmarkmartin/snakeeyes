From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeExtent UnicodeJoinSource
  UnicodeJoinText UnicodeCopyWriter UnicodeSliceRoute.

Local Open Scope Z_scope.

Definition ul_sized c s := class_kind c * character_count s ≤ max_int i64.
Definition ul_start p x i := ui_payload p x +ₗ (class_kind (ui_class x) * i).

Lemma ul_byte_count c s :
  Z.of_nat (length (uj_units c s)) = class_kind c * character_count s.
Proof. rewrite uj_units_size payload_length; first done. rewrite /character_count. lia. Qed.

Lemma ul_fits c s i j : uj_fits c s -> uj_fits c (ul_slice s i j).
Proof. intros Hs. by apply Forall_take, Forall_drop. Qed.

Lemma ul_offset_fits c s i :
  ul_sized c s -> 0 ≤ i < character_count s -> class_kind c * i ∈ i64.
Proof.
  rewrite /ul_sized. intros Hsize Hi. have [_ [[Hk _] _]] := class_footprint c.
  change (-2^63 ≤ class_kind c * i ≤ max_int i64). nia.
Qed.

Section Spans.
  Context `{!refinedcG Σ}.

  Definition ul_window p x s i j :=
    let a := ul_start p x i in
    let bytes := uj_units (ui_class x) (ul_slice s i j) in
    (a ↦{ui_share x} bytes ∗ (a ↦{ui_share x} bytes -∗ uj_source p x))%I.

  (* The selected prefix of the suffix uses the input's original
     share. A zero-length span still witnesses a valid location. *)
  Lemma ul_window_open p x s i j :
    uj_text x s -> 0 ≤ i < character_count s ->
    uj_source p x -∗ ul_window p x s i j.
  Proof.
    iIntros ([_ [_ Hbytes]] Hi) "(%Hshape & Hlen & Hstate & Hfields & Hraw)".
    set left := take (Z.to_nat i) s.
    set right := drop (Z.to_nat (ul_count s i j)) (drop (Z.to_nat i) s).
    have Hsplit : ui_bytes x =
        uj_units (ui_class x) left ++ (uj_units (ui_class x) (ul_slice s i j) ++
          uj_units (ui_class x) right).
    { rewrite Hbytes -!uj_units_app /left /right /ul_slice !take_drop. done. }
    have Haddr : Z.of_nat (length (uj_units (ui_class x) left)) = class_kind (ui_class x) * i.
    { rewrite ul_byte_count /left /character_count length_take.
      have -> : Z.of_nat (Nat.min (Z.to_nat i) (length s)) = i
        by rewrite /character_count in Hi; lia.
      done. }
    iEval (rewrite Hsplit !heap_mapsto_app Haddr) in "Hraw".
    iDestruct "Hraw" as "(Hleft & Hmid & Hright)".
    rewrite /ul_window /ul_start. iFrame "Hmid". iIntros "Hmid".
    rewrite /uj_source Hsplit !heap_mapsto_app Haddr. by iFrame.
  Qed.
End Spans.
