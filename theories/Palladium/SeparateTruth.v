From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Objects Result Length Truth.
From SnakeEyes.Palladium Require Import Language Sequences Analysis DecisionAnalysis
  TruthTest TruthSequence TruthPredict.

(* An independent table of effective methods for truth. This profile
   has no boolean method and a fixed truth-length table. Ordinary
   length lookup still uses the current world's mutable slot table. *)
Section Tables.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Variable table : gmap Id length_slot.
  Implicit Types (w : sequence_state Id) (x : Id).

  Definition truth_world w := SequenceState (storage w) table.
  Definition separate_slots w x := truth_slots ∅ (truth_world w) x.
  Definition separate_question := ask_truth separate_slots (test_method fault)
    (count_method limit fault).

  Theorem separate_answer x w out after :
    separate_question tt x w out after <->
    out = fallback limit fault (truth_world w) x ∧ after = w.
  Proof.
    have Hnone : bool_lookup ∅ (truth_world w) x = None.
    { rewrite /bool_lookup. destruct (objects _ !! _) as [[d|]|]; by rewrite ?lookup_empty. }
    rewrite /separate_question /ask_truth /fallback.
    destruct (effective_slot (truth_world w) x) as [k|] eqn:Hk.
    - have Hr : select_truth (separate_slots w x) = LengthSlot (inr k)
        by rewrite /separate_slots /truth_slots Hnone Hk.
      rewrite (count_edge _ _ _ _ _ _ _ _ Hr). split.
      + by intros (r & [-> ->] & ->).
      + intros [-> ->]. by eexists.
    - apply default_edge. by rewrite /separate_slots /truth_slots Hnone Hk.
  Qed.
End Tables.

(* Import a possible fact about the payload count. Copy back the
   original size method, never the method used for truth. *)
Definition probing info k := Facts (stored_count info) (Some k).
Definition keep_size info changed := Facts (stored_count changed) (known_slot info).
Definition restore_size info (p : prediction facts) :=
  Predict (keep_size info <$> when_true p) (keep_size info <$> when_false p) (when_error p).
Definition probe_length limit info k := length_prediction limit (probing info k).

Definition separate_prediction limit selected (_ : unit) (_ : nat) info :=
  Some (match selected with
        | None => Predict (Some info) None false
        | Some k => restore_size info (probe_length limit info k)
        end).

Lemma chosen_restore info p b :
  chosen (restore_size info p) b = (keep_size info <$> chosen p b).
Proof. by destruct b. Qed.

Lemma restore_possible info p b :
  possible (restore_size info p) b <-> possible p b.
Proof. rewrite /possible chosen_restore. apply fmap_is_Some. Qed.

Lemma restored_length limit info k b changed :
  chosen (restore_size info (probe_length limit info k)) b = Some changed ->
  changed = keep_size info (refine_length (probing info k) b).
Proof.
  rewrite chosen_restore. intros (a & Ha & ->)%fmap_Some.
  by apply length_changed in Ha as ->.
Qed.
