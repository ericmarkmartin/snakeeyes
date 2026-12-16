From Stdlib Require Import ZArith Lia.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Length ContainerSize
  KeyedSize Indexed SequenceStorage GraphTuple GraphCollection GraphCollectionAPI
  GraphIndex GraphList GraphSlot GraphSigned SignedScript GraphCollectionExample GraphSize.
From SnakeEyes.Iris Require Import Contract Effects Ownership GraphList GraphListExample
  GraphSignedExample SignedScript GraphSize.

Local Notation state := (queue_state nat).
Local Notation base m := (SignedScript.callbacks config bounds m).
Local Notation fields m := (sizes config m).

(* A Python-level __len__ override populates both protocol slots.
   The two calls share an implementation but dispatch independently. *)
Definition action m := GraphSize.size config m (base m)
  (has_seq_length (base m)) (seq_length (base m)).

Lemma reverse_at m protocol :
  effect_at (action m protocol 8) before (measured config m sample) flipped.
Proof.
  intros out last.
  pose slot := match protocol with
    | MappingSize => MappingMethod
    | _ => SequenceMethod
    end.
  unfold action.
  rewrite (selected config m (base m) (has_seq_length (base m)) (seq_length (base m))
    protocol slot before 8 out last ltac:(by destruct protocol)).
  by destruct protocol.
Qed.

Lemma missing_at m protocol :
  effect_at (action m protocol 4) before (Raised 6) before.
Proof.
  apply (GraphSize.absent config m (base m) (has_seq_length (base m)) (seq_length (base m))
    protocol before 4). by destruct protocol.
Qed.

Lemma reverse_and_count m protocol :
  readable_after (fields m) ListItems (action m protocol) 8 before /\
  effect_at (size_then_payload (fields m) ListItems (action m protocol) 8) before
    (measured config m sample) flipped.
Proof.
  have Hstep := reverse_at m protocol.
  destruct (measured config m sample) as [n|e] eqn:Heq.
  - apply (KeyedSize.measure_at (fields m) ListItems
      (λ x (_ : unit), action m protocol x) 8 tt before n flipped n Hstep).
    apply (sizes_exact config m ListPayload flipped 8 [4;5;5] n eq_refl). exact Heq.
  - exact (KeyedSize.measure_error (fields m) ListItems
      (λ x (_ : unit), action m protocol x) 8 tt before e flipped Hstep).
Qed.

Section Resources.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
            !ghost_varG Σ (option nat), !ghost_varG Σ state}.
  Local Notation active := (GraphList.runtime config).
  Local Notation method γ η δ ζ m := (SignedScript.flip config m γ η δ ζ).
  Local Notation handlers γ η δ ζ m :=
    (GraphSize.then_payload config m γ η δ ζ (base m) (has_seq_length (base m))
      (seq_length (base m)) (method γ η δ ζ m) (method γ η δ ζ m)).

  Lemma reverse_read m protocol :
    ⊢ |==> ∃ γ η δ ζ, active γ η δ ζ flipped (pending (measured config m sample)) ∗
      root γ 8 ∗ root γ 4 ∗ ⌜size_then_payload (fields m) ListItems (action m protocol) 8
        before (measured config m sample) flipped⌝.
  Proof.
    iMod GraphSignedExample.setup as (γ η δ ζ) "(Hw & Hx & Hr)".
    destruct (reverse_and_count m protocol) as [Hvalid Hdone].
    iPoseProof (flip_contract config bounds m γ η δ ζ) as "#Hmethod".
    iMod (handlers γ η δ ζ m protocol ListPayload 8 before (realize_flip config m γ η δ ζ)
      (realize_flip config m γ η δ ζ) Hvalid
      with "Hmethod Hmethod Hx Hw") as (out after Hstep) "[Hx Hw]".
    destruct (proj1 (Hdone out after) Hstep) as [-> ->].
    iModIntro. iExists γ,η,δ,ζ. iFrame. iPureIntro. by apply Hdone.
  Qed.

  Lemma unsupported m protocol :
    ⊢ |==> ∃ γ η δ ζ, active γ η δ ζ before (Some 6) ∗ root γ 8 ∗ root γ 4 ∗
      ⌜action m protocol 4 before (Raised 6) before⌝.
  Proof.
    iMod GraphSignedExample.setup as (γ η δ ζ) "(Hw & Hx & Hr)".
    iPoseProof (flip_contract config bounds m γ η δ ζ) as "#Hmethod".
    iMod (GraphSize.execute config m γ η δ ζ (base m) (has_seq_length (base m))
      (seq_length (base m)) (method γ η δ ζ m) (method γ η δ ζ m)
      protocol 4 before (Raised 6) before (realize_flip config m γ η δ ζ)
      (realize_flip config m γ η δ ζ) (missing_at m protocol)
      with "Hmethod Hmethod Hr Hw") as "[Hr Hw]".
    iModIntro. iExists γ,η,δ,ζ. iFrame. iPureIntro. by apply missing_at.
  Qed.
End Resources.
