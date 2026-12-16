From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Contract Ownership Size RootList SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Resources Typing Sequences Length
  Identity SharedReaders TupleReaders SequenceImport ReturnObject FrameLink FrameTyping FrameSafety.

Definition tuple_pair {Id} (x : Id) (i j : Z) : linked_process Id paired_call :=
  Callee (Running [x] (validate_item i)) (test_item j).

Section Safety.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault x wanted : Id.
  Variable header : sequence_header Id.
  Variable items : list Id.
  Variable i j : Z.
  Local Notation active := (paired_model limit fault (x,wanted)).
  Local Notation answer := (readers_answer fault wanted items i j).
  Local Notation table w := (payloads (storage w) !! x = Some (header,Published TuplePayload items)).

  Definition readerΣ : gFunctors :=
    #[invΣ; sequencesΣ Id; ghost_varΣ bool;
      ghost_varΣ (machine_state (result_world (sequence_state Id) Id) Id);
      ghost_varΣ (machine_state (sequence_state Id) Id)].

  (* The two clients typecheck at arbitrary positive fractions. Allocate
     the whole tuple once, split it equally and recombine the shares on
     either exit, including propagation of a callee's error. *)
  Theorem tuple_readers_safe (w : sequence_world Id) methods :
    heap_closed (sequence_heap w) -> consistent w ->
    payloads w !! x = Some (header,Published TuplePayload items) ->
    live (sequence_heap w) fault ->
    adequate (Λ := linked_machine active) NotStuck (tuple_pair x i j)
      (inl ((SequenceState w methods,None),None))
      (caller_exit objects (λ out σ, out = answer ∧ table σ.1 ∧ live (objects σ.1) x)).
  Proof.
    intros Hclosed Hvalid Hrow Hfault. apply (linked_state_adequacy active objects readerΣ).
    have Hlive : Forall (live (sequence_heap w)) [x].
    { constructor; last constructor. eexists. exact (Hvalid _ _ _ Hrow). }
    iIntros (δ ε).
    iMod (bootstrap_snapshot w methods [x] fault Hclosed Hvalid Hlive Hfault)
      as (γ η) "(Hr & Hw & Hsnap)".
    iDestruct (snapshot_row γ η w x header TuplePayload items Hvalid Hrow with "Hsnap")
      as "[Hpub _]".
    iModIntro. iExists γ, (sequence_extra fault γ η),
      (readers γ η x header TuplePayload items (1/2)%Qp (1/2)%Qp),
      (read_post γ η x header TuplePayload items (1/2+1/2)%Qp (λ _ out, out = answer)).
    iFrame "Hr Hw". iSplit; first done. iSplit; first by iPureIntro; apply tuple_readers_typed.
    iSplitL "Hpub"; first by rewrite readers_evidence Qp.div_2.
    iIntros (after out) "Hw [%He Hpub]". iEval (rewrite state_store) in "Hw".
    iDestruct "Hw" as (rs) "[Hs _]". iDestruct (payload_lookup with "Hs Hpub") as %Hrow'.
    iDestruct "Hs" as "(%Hvalid' & _)". iPureIntro. split; first done.
    split; first done. eexists. exact (Hvalid' _ _ _ Hrow').
  Qed.
End Safety.
