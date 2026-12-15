From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed SequenceStorage.
Require SnakeEyes.Runtime.SliceIndices.
From SnakeEyes.Palladium Require Import Language Sequences Items ListPop RelativeIndex
  UpdateTrace NamedTrace.

(* A read can call into a runtime that changes the world. The update
   implementations must therefore agree at every successful successor. *)
Section Compare.
  Context {W Id A B F G : Type}.
  Variable m : runtime_model W Id A F.
  Variable m' : runtime_model W Id B G.
  Variable n n' : Z.
  Variable f : F.
  Variable f' : G.
  Variable x : Id.
  Variable w : W.

  Theorem update_runs_match :
    (∀ r next, read_payload m n x w r next <-> read_payload m' n' x w r next) ->
    (∀ y mid, read_payload m' n' x w (Returned y) mid ->
      ∀ r next, invoke_callback m f x mid r next <-> invoke_callback m' f' x mid r next) ->
    ∀ count status final,
      update_run m n f x w count status final <-> update_run m' n' f' x w count status final.
  Proof.
    intros Hread Hcall count status final. split.
    - intros (out & after & Htrace & -> & ->)%execution_trace. apply trace_execution.
      eapply update_trace_incl; last exact Htrace.
      + intros r next Hr. by apply Hread.
      + intros y mid Hget r next Hnext. apply (Hcall y mid); [by apply Hread|done].
    - intros (out & after & Htrace & -> & ->)%execution_trace. apply trace_execution.
      eapply update_trace_incl; last exact Htrace.
      + intros r next Hr. by apply Hread.
      + intros y mid Hget r next Hnext. by apply (Hcall y mid Hget).
  Qed.
End Compare.

Section Lowering.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Variable fail : bool.
  Variable x : Id.
  Variable w : sequence_state Id.
  Variable header : sequence_header Id.
  Variable items : list Id.
  Variable n : Z.
  Local Notation dynamic := (relative_model limit fault fail).
  Local Notation specialized := (erase_model limit fault fail).

  (* Any count works for nonnegative indices. A negative one requires
     the published count, which can differ from the effective length. *)
  Theorem specialize_pop count :
    published_row header ListPayload items x w ->
    ((0 ≤ n)%Z ∨ count = length items) ->
    let i := pop_index count n in
    ∀ steps status final,
      update_run dynamic n n x w steps status final <->
      update_run specialized i (cut_one i) x w steps status final.
  Proof.
    intros Hrow Hcount i.
    have -> : i = pop_index (length items) n.
    { destruct Hcount as [Hn|Hlen]; last by rewrite /i Hlen.
      rewrite /i /pop_index /SliceIndices.offset. by rewrite (proj2 (Z.ltb_ge _ _) Hn). }
    apply update_runs_match.
    - apply (relative_exact (item_action fault) n header ListPayload items x w Hrow).
    - intros y mid Hget. apply (item_exact _ _ _ _ _ _ _ _ _ Hrow) in Hget as [_ ->].
      apply (relative_exact (λ j, erase_action fault fail (cut_one j))
        n header ListPayload items x w Hrow).
  Qed.
End Lowering.
