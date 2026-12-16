From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed Construction Objects
  SequenceStorage BuilderProfile TuplePack Packing.
From SnakeEyes.Iris Require Import Ownership SequenceStorage CoveredLoans BuilderState.

Section Cache.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Local Notation fx := (builder_effects policy).
  Local Notation family := TuplePayload.
  Local Notation header := (fresh_header fx family).
  Local Notation state := (builder_runtime policy γ η ρ).

  (* The cached tuple owns a root and its initialized empty row. Every
     caller gets an independent root for the same object. *)
  Definition cache empty :=
    (root γ empty ∗ published γ η empty 1 header family [])%I.
  Definition packing_state empty w err := (state w err ∗ cache empty)%I.

  Lemma empty_contents empty w err :
    packing_state empty w err -∗
    ⌜contents (arrays (builder_model policy)) family w empty = Some []⌝.
  Proof.
    iIntros "[(%rs & Hs & _) [_ Hempty]]".
    iDestruct (payload_lookup with "Hs Hempty") as %Hempty.
    iPureIntro. by eapply public_contents.
  Qed.

  Lemma known_class empty w err :
    packing_state empty w err -∗ ⌜is_class (sequence_heap w) (payload_class policy family)⌝.
  Proof.
    iIntros "[Hw _]". by iApply (payload_class_valid policy γ η ρ w err family with "Hw").
  Qed.

  Lemma item_live empty :
    ⊢ readable (packing_state empty) (root γ) (λ w, live (sequence_heap w)).
  Proof.
    iIntros "!>" (x w) "Hx [(%rs & Hs & _) _]". by iApply (sequence_root_live with "Hs Hx").
  Qed.

  Context `{!Infinite Id}.

  (* One-time initialization is separate from the later per-call
     capacity check. The empty tuple needs no element slots. *)
  Lemma reserve_empty w :
    state w None ==∗ packing_state (fresh_sequence w) (assembled policy [] w) None.
  Proof.
    iIntros "Hw".
    iDestruct (payload_class_valid policy γ η ρ w None family with "Hw") as %Hclass.
    iDestruct "Hw" as (rs) "[Hs Hr]".
    iMod (create_builder fx γ η w rs _ family 0%Z (Z.le_refl _) (fresh_sequence_absent w)
      Hclass with "Hs") as "(Hs & Hb & _)".
    iMod (fill_batch fx γ η _ _ _ _ family [] with "Hs Hb") as "(Hs & Hb & _)".
    { intros x Hx. by inversion Hx. }
    iMod (publish_builder fx γ η _ _ _ _ family [] with "Hs Hb") as "(Hs & Ht & Hx & _)".
    iModIntro. iFrame "Ht Hx". iExists _. by iFrame.
  Qed.
End Cache.
