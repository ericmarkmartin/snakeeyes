From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace EffectProgram
  Length ContainerSize Indexed SequenceStorage GraphTuple HintExample GraphCollection
  GraphCollectionAPI GraphIndex GraphList GraphListEdit GraphSlot GraphSigned SignedScript GraphSize
  CheckGraph GraphCollectionExample AppendLength.
From SnakeEyes.Iris Require Import Contract Argument Effects Ownership Publication
  Realization RealizeEffects DependentEffect IndexDispatch GraphList GraphListEdit GraphListAPI
  GraphMeasure GraphListRelease GraphSigned SignedScript GraphSize SignedExecution
  GraphListExample GraphSignedExample SequenceBootstrap AppendLength MeasuredItem.

Local Notation state := (queue_state nat).
Local Notation extend w xs := (edit w 8 derived xs).
Local Notation owned := (({[+ 8 +]} ⊎ {[+ 4 +]}) : gmultiset nat).

(* A checked list subclass in the four-slot profile. Identity 8 also
   occurs in the list after each successful sequence length call. *)
Definition one := QueueState
  (put_payload (SequenceWorld classes ∅) 8 derived (Published ListPayload [5])) [] [] [9].
Definition two := extend one [5;8].
Definition three := extend two [5;8;8].
Definition four := extend three [5;8;8;8].
Definition shortened := extend three [5;8].
Definition missed := extend shortened [5;8;8].
Definition assigned := extend (extend missed [5;8;8;8]) [5;8;8;4].

Lemma one_ready : safe config one.
Proof.
  constructor.
  - apply check_live_exact. reflexivity.
  - reflexivity.
  - intros []. all: apply check_class_exact; reflexivity.
  - apply check_live_exact. reflexivity.
  - intros e. apply check_live_exact. reflexivity.
  - repeat constructor. set_solver.
  - intros x Hx. have -> : x = 9 by set_solver. reflexivity.
Qed.

Lemma one_closed : heap_closed (heap one).
Proof. apply check_closed_exact. vm_compute. reflexivity. Qed.

Local Ltac known_row := split; [done|discriminate].

Section Traces.
  Variable m : Z.
  Variable reported : length_value m.
  Local Notation size := (AppendLength.size config profile m reported).
  Local Notation model := (AppendLength.signed config profile m reported).

  Lemma first_size : effect_at (size ObjectSize 8) one (Returned reported) two.
  Proof.
    exact (size_at config profile m reported ObjectSize one 8 derived [5]
      ltac:(known_row) ltac:(discriminate)).
  Qed.

  Lemma next_size : effect_at (size ObjectSize 8) two (Returned reported) three.
  Proof.
    exact (size_at config profile m reported ObjectSize two 8 derived [5;8]
      ltac:(known_row) ltac:(discriminate)).
  Qed.

  Lemma inherited : effect_at (size MappingSize 8) three (measured config m [5;8;8]) three.
  Proof. exact (mapping_at config profile m reported three 8 derived [5;8;8] ltac:(known_row)). Qed.

  Lemma sequence : effect_at (size SequenceSize 8) three (Returned reported) four.
  Proof.
    exact (size_at config profile m reported SequenceSize three 8 derived [5;8;8]
      ltac:(known_row) ltac:(discriminate)).
  Qed.

  Lemma no_fallback : effect_at (size ObjectSize 8) four (Raised 7) four.
  Proof.
    exact (size_at config profile m reported ObjectSize four 8 derived [5;8;8;8]
      ltac:(known_row) ltac:(discriminate)).
  Qed.

  Hypothesis seven : length_Z reported = 7%Z.

  Lemma self_get :
    effect_at (λ w, sequence_read model 8 w (-6)) one (Returned 8) two.
  Proof.
    have Hread := negative_read config profile m reported one 8 derived [5] (-6)
      ltac:(known_row) ltac:(lia) eq_refl.
    by rewrite seven in Hread.
  Qed.

  Lemma self_delete :
    effect_at (λ w, sequence_write model None 8 w (-5)) two (Returned tt) shortened.
  Proof.
    intros out last.
    rewrite (negative_write config profile m reported two 8 derived [5;8] (-5)
      None _ _ ltac:(known_row) ltac:(lia) eq_refl) seven.
    change (out = Returned tt /\ release_item (storage config) 8 shortened last <->
      out = Returned tt /\ last = shortened).
    by rewrite direct.
  Qed.

  Lemma out_of_range :
    effect_at (λ w, sequence_read model 8 w (-1)) shortened (Raised 6) missed.
  Proof.
    have Hread := negative_read config profile m reported shortened 8 derived [5;8] (-1)
      ltac:(known_row) ltac:(lia) eq_refl.
    by rewrite seven in Hread.
  Qed.

  Lemma self_set :
    effect_at (λ w, sequence_write model (Some 4) 8 w (-4)) missed (Returned tt) assigned.
  Proof.
    intros out last.
    rewrite (negative_write config profile m reported missed 8 derived [5;8;8] (-4)
      (Some 4) _ _ ltac:(known_row) ltac:(lia) eq_refl) seven.
    change (out = Returned tt /\ release_item (storage config) 8 assigned last <->
      out = Returned tt /\ last = assigned).
    by rewrite direct.
  Qed.

  Lemma direct_read :
    effect_at (λ w, sequence_read model 8 w 3) assigned (Returned 4) assigned.
  Proof.
    exact (positive_read config profile m reported assigned 8 derived [5;8;8;4] 3
      ltac:(known_row) ltac:(lia)).
  Qed.

  Lemma failed_get :
    effect_at (λ w, sequence_read model 8 w (-1)) assigned (Raised 7) assigned.
  Proof.
    exact (growth_refused config profile m reported (read_item model) Fetch
      assigned 8 derived [5;8;8;4] (-1) ltac:(known_row) ltac:(lia) eq_refl).
  Qed.
End Traces.

Definition seven : length_value 7 := make_length (m:=7) 7 ltac:(lia).
Local Notation sq := (AppendLength.callbacks config profile 7 seven).
Local Notation size := (AppendLength.size config profile 7 seven).
Local Notation method := (AppendLength.callback config profile 7 seven).
Local Notation action := (size ObjectSize).
Local Notation counter γ η δ ζ := (GraphMeasure.measure config γ η δ ζ 7 ListPayload).
Local Notation first γ η δ ζ := (GraphSize.read config 7 γ η δ ζ sq
  SignedScript.available (method γ η δ ζ) (counter γ η δ ζ) ObjectSize).

Section Resources.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
            !ghost_varG Σ (option nat), !ghost_varG Σ state}.
  Local Notation active := (GraphList.runtime config).
  Local Notation stayed :=
    (λ (_ : gmultiset nat) (_ : nat) (w after : state), after = w).

  Lemma setup :
    ⊢ |==> ∃ γ η δ ζ, active γ η δ ζ one None ∗ root γ 8 ∗ root γ 4.
  Proof.
    iMod (SequenceBootstrap.start config one owned one_ready) as (γ η δ ζ) "(Hw & _ & _ & Hr)".
    - apply put_consistent. intros x h phase. by rewrite lookup_empty.
    - apply public_put. by apply public_empty.
    - exact one_closed.
    - intros x Hx. have [->|->] : x = 8 \/ x = 4 by multiset_solver.
      all: apply check_live_exact; reflexivity.
    - intros x Hx. inversion Hx.
    - intros x Hx. inversion Hx.
    - iEval (rewrite big_sepMS_disj_union !big_sepMS_singleton) in "Hr".
      iModIntro. iExists γ,η,δ,ζ. iFrame "Hr". by iExists owned.
  Qed.

  Lemma handled γ η δ ζ w e :
    active γ η δ ζ w (Some e) ==∗ active γ η δ ζ w None.
  Proof.
    iDestruct 1 as (rs) "Hw".
    iMod (GraphList.clear config γ η δ ζ w rs e with "Hw") as "Hw". by iExists rs.
  Qed.

  Lemma first_contract γ η δ ζ :
    ⊢ unary_spec (active γ η δ ζ) (logical_handle (root γ)) action (first γ η δ ζ).
  Proof.
    iApply (GraphSize.size_contract config 7 γ η δ ζ sq SignedScript.available
      (AppendLength.mapping config 7) (method γ η δ ζ) (counter γ η δ ζ)
      ObjectSize with "[] []").
    - iApply sequence_contract.
    - iApply mapping_contract.
  Qed.

  Lemma first_returns γ η δ ζ :
    realizable (Σ:=Σ) (first γ η δ ζ).
  Proof.
    exact (GraphSize.realize_read config 7 γ η δ ζ sq SignedScript.available
      (method γ η δ ζ) (counter γ η δ ζ) ObjectSize
      (realize_callback config profile 7 seven γ η δ ζ)
      (realize_measure config γ η δ ζ 7 ListPayload)).
  Qed.

  (* On the first call the post-mutation row is too short. After
     handling that exception the next call borrows the newly added
     alias. A third attempt at capacity fails before any item read. *)
  Lemma retry γ η δ ζ :
    root γ 8 -∗ active γ η δ ζ one None ==∗
    root γ 8 ∗ active γ η δ ζ three None ∗ ⌜live (heap three) 8⌝.
  Proof.
    iIntros "Hx Hw". iPoseProof (first_contract γ η δ ζ) as "#Hapi".
    iMod (MeasuredItem.success config bounds γ η δ ζ ListPayload 2
      (first γ η δ ζ) action 8 one seven two [5;8]
      (first_returns γ η δ ζ) (first_size 7 seven) eq_refl with "Hapi Hx Hw")
      as (v Hv) "[Hx Hw]".
    change (v = None) in Hv. subst v.
    iMod (handled γ η δ ζ two 6 with "Hw") as "Hw".
    iMod (MeasuredItem.success config bounds γ η δ ζ ListPayload 2
      (first γ η δ ζ) action 8 two seven three [5;8;8]
      (first_returns γ η δ ζ) (next_size 7 seven) eq_refl with "Hapi Hx Hw")
      as (v Hv) "[Hx Hw]".
    change (live (heap three) 8 /\ v = Some 8) in Hv.
    destruct Hv as [Hlive ->]. by iFrame.
  Qed.

  Lemma protocols :
    ⊢ |==> ∃ γ η δ ζ, active γ η δ ζ four (Some 7) ∗ root γ 8 ∗ root γ 4.
  Proof.
    iMod setup as (γ η δ ζ) "(Hw & Hx & Hy)".
    iMod (retry γ η δ ζ with "Hx Hw") as "(Hx & Hw & _)".
    iMod (AppendLength.run_size config profile 7 seven γ η δ ζ
      MappingSize 8 three _ three (inherited 7 seven) with "Hx Hw") as "[Hx Hw]".
    iMod (AppendLength.run_size config profile 7 seven γ η δ ζ
      SequenceSize 8 three (Returned seven) four (sequence 7 seven) with "Hx Hw")
      as "[Hx Hw]".
    iMod (MeasuredItem.stopped config bounds γ η δ ζ ListPayload 2
      (first γ η δ ζ) action 8 four 7 four (first_returns γ η δ ζ)
      (no_fallback 7 seven) with "[] Hx Hw") as "[Hx Hw]"; first iApply first_contract.
    iModIntro. iExists γ,η,δ,ζ. iFrame.
  Qed.

  (* Negative indexing can reach the very edge added by the callback.
     Retain that return while a later deletion and assignment remove
     separate occurrences of the receiver. *)
  Lemma indexed :
    ⊢ |==> ∃ γ η δ ζ, active γ η δ ζ assigned (Some 7) ∗
      root γ 8 ∗ root γ 8 ∗ root γ 4 ∗ root γ 4.
  Proof.
    iMod setup as (γ η δ ζ) "(Hw & Hx & Hy)".
    iPoseProof (postponed config γ η δ ζ profile) as "#Hdrop".
    iMod (AppendLength.run_get config profile 7 seven γ η δ ζ (postpone γ)
      one 8 (-6) (Returned 8) two (self_get 7 seven eq_refl)
      with "Hx Hw") as "(Hx & Hkeep & Hw)".
    iMod (AppendLength.run_change config profile 7 seven γ η δ ζ (postpone γ) stayed
      two 8 (-5) None (Returned tt) shortened (realize_postpone γ) (self_delete 7 seven eq_refl)
      with "Hdrop Hx [] Hw") as "(Hx & _ & Hw)"; first done.
    iMod (AppendLength.run_get config profile 7 seven γ η δ ζ (postpone γ)
      shortened 8 (-1) (Raised 6) missed (out_of_range 7 seven eq_refl)
      with "Hx Hw") as "(Hx & _ & Hw)".
    iMod (handled γ η δ ζ missed 6 with "Hw") as "Hw".
    iMod (AppendLength.run_change config profile 7 seven γ η δ ζ (postpone γ) stayed
      missed 8 (-4) (Some 4) (Returned tt) assigned (realize_postpone γ) (self_set 7 seven eq_refl)
      with "Hdrop Hx Hy Hw") as "(Hx & Hy & Hw)".
    iMod (AppendLength.run_get config profile 7 seven γ η δ ζ (postpone γ)
      assigned 8 3 (Returned 4) assigned (direct_read 7 seven)
      with "Hx Hw") as "(Hx & Hvalue & Hw)".
    iMod (AppendLength.run_get config profile 7 seven γ η δ ζ (postpone γ)
      assigned 8 (-1) (Raised 7) assigned (failed_get 7 seven)
      with "Hx Hw") as "(Hx & _ & Hw)".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.
End Resources.
