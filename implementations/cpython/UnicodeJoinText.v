From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CPython Require Import UnicodeUnit UnicodeClass UnicodeMaximum UnicodePayload
  UnicodeJoinMaximum UnicodeJoinSource UnicodeJoinSources UCS4Input.

Local Open Scope Z_scope.

(* The representation accepts over-wide storage and lone surrogates.
   Both can occur in a string passed from a C caller. *)
Definition uj_fits c (s : text) := Forall (λ a, 0 ≤ a ≤ class_limit c) s.
Definition uj_units c s := native_units (class_width c) s.

Definition uj_text x s :=
  ui_count x = length s ∧ uj_fits (ui_class x) s ∧ ui_bytes x = uj_units (ui_class x) s.

Lemma uj_valid c s : uj_fits c s -> valid_text s.
Proof.
  intros Hs. eapply Forall_impl; [exact Hs|]. intros a [Ha Hb]. rewrite /codepoint.
  have H : class_limit c ≤ 1114111 by destruct c. lia.
Qed.

Lemma uj_representable c s :
  uj_fits c s -> Forall (λ a, a ∈ unit_type (class_width c)) s.
Proof. intros Hs. eapply Forall_impl; [exact Hs|]. exact (class_fits c). Qed.

Lemma uj_fits_pair c d a b :
  uj_fits c a -> uj_fits d b -> uj_fits (join_class c d) (a ++ b).
Proof.
  intros Ha Hb. apply Forall_app. rewrite join_limit. split.
  - eapply Forall_impl; [exact Ha|]. intros k [Hlo Hhi]. lia.
  - eapply Forall_impl; [exact Hb|]. intros k [Hlo Hhi]. lia.
Qed.

Lemma uj_units_app c a b : uj_units c (a ++ b) = uj_units c a ++ uj_units c b.
Proof. by rewrite /uj_units /native_units flat_map_app. Qed.

Lemma uj_text_pair x y a b :
  uj_text x a -> uj_text y b ->
  uj_count x y = character_count (a ++ b) ∧ uj_fits (uj_class x y) (a ++ b).
Proof.
  intros [Hx [Ha _]] [Hy [Hb _]]. split.
  - by rewrite /uj_count Hx Hy /character_count length_app.
  - by apply uj_fits_pair.
Qed.

Lemma uj_units_same c d s : class_kind c = class_kind d -> uj_units c s = uj_units d s.
Proof. by destruct c, d. Qed.

Lemma uj_bytes_same x y a b :
  uj_text x a -> uj_text y b -> class_kind (ui_class x) = class_kind (ui_class y) ->
  ui_bytes x ++ ui_bytes y = uj_units (uj_class x y) (a ++ b).
Proof.
  intros [_ [_ Hx]] [_ [_ Hy]] Hw. rewrite Hx Hy uj_units_app.
  have Hk : class_kind (uj_class x y) = class_kind (ui_class y).
  { by rewrite /uj_class join_width Hw Z.max_id. }
  by rewrite (uj_units_same _ _ a Hw) (uj_units_same _ _ a Hk) (uj_units_same _ _ b Hk).
Qed.

Section Result.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition uj_plain new p c s :=
    (⌜valid_text s ∧ uj_fits c s⌝ ∗
      unicode_record token new p c (character_count s) (uj_units c s))%I.

  Lemma uj_concat_text new p x y a b :
    uj_text x a -> uj_text y b -> class_kind (ui_class x) = class_kind (ui_class y) ->
    unicode_record token new p (uj_class x y) (uj_count x y) (ui_bytes x ++ ui_bytes y) -∗
    uj_plain new p (uj_class x y) (a ++ b).
  Proof.
    intros Hx Hy Hw. have [Hn Hfit] := uj_text_pair _ _ _ _ Hx Hy.
    rewrite Hn (uj_bytes_same _ _ _ _ Hx Hy Hw).
    iIntros "$". iPureIntro. split; last done. exact (uj_valid _ _ Hfit).
  Qed.
End Result.
