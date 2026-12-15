From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed Collections
  SequenceIterator Remainder.
From SnakeEyes.Iris Require Import Contract Effects Reference ObjectCall
  CollectionCall Collections ReuseInput.

Section Reuse.
  Context {Σ : gFunctors} {W O E P H V : Type}.
  Variable m : collection_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : P -> O -> iProp Σ.
  Variable owns : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.

  Lemma sequence_unary k entry :
    collect_spec m runtime receiver (sequence_op k) entry -∗
    unary_spec runtime receiver (collect_call m (sequence_op k)) entry.
  Proof.
    iIntros "#H !>" (p x w) "Hp Hw".
    iApply ("H" with "[] Hp Hw"). iPureIntro. by destruct k.
  Qed.

  Definition post p x w v :=
    (receiver p x ∗ owned_post runtime denotes owns (remaining m release x w) v)%I.

  Lemma run_remaining make invoke drop p x w :
    collect_spec m runtime receiver SequenceTuple (owned_binding denotes owns make) -∗
    collect_spec m runtime receiver SequenceList (owned_binding denotes owns invoke) -∗
    release_spec runtime denotes owns release drop -∗ owned_test owns test -∗
    receiver p x -∗ runtime w None -∗
    run make p (λ v,
      (⌜denotes v None⌝ ∗ ∀ z, ⌜denotes z None⌝ -∗ post p x w z) ∨
      (∃ h, ⌜denotes v (Some h)⌝ ∗ test h ∗
        run invoke p (λ r, ⌜∃ value, denotes r value⌝ ∗ run drop v (λ _, post p x w r))))%I.
  Proof.
    iIntros "Htuple Hlist Hdrop Htest Hp Hw".
    iPoseProof (sequence_unary TuplePayload _ with "Htuple") as "Htuple".
    iPoseProof (sequence_unary ListPayload _ with "Hlist") as "Hlist".
    iApply (run_reuse_input runtime receiver owns denotes test release
      (collect_call m SequenceTuple) (collect_call m SequenceList)
      make invoke drop p x w with "Htuple Hlist Hdrop Htest Hp Hw").
  Qed.
End Reuse.
