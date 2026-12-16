From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Truth Text BufferAccess
  ParseArgs ParseKeywords ParseUnits ParseScalars ParseGuards ParseStrings ParseViews
  ParseChoice SparsePinned KeywordCode KeywordScan KeywordSteps KeywordRollback.

(* Specialize the three-step path to s*|O$p and s*|O!$p. A real export
   is pinned across both truth testing and release of the test object. *)
Section Paths.
  Context {W O B K T E : Type}.
  Variable vm : view_model W O B K T E.
  Variable sm : scalar_model W O E.
  Variable gm : guard_model W O E.
  Variable c : control W O E.
  Local Notation model := (choice (choice (buffers vm) (scalars sm)) (guarded gm)).
  Local Notation access := (exports (sources vm)).
  Local Notation output := (view T O B + Z + W * O)%type.
  Local Notation slot := (λ i, inl (inl (Exported i)) : output).
  Local Notation word := (λ b, inl (inr (truth_int IsTrue b)) : output).
  Local Notation source := (inl (inl TextBuffer)).
  Local Notation test := (inl (inr Predicate)).

  Definition prefix x z w i ready :=
    route vm TextBuffer x w = Request false /\
    exists acquired dropped skipped,
      returns (acquire access x 0%Z w) (Returned i) acquired /\
      fixed (release c x None acquired) dropped /\
      returns (get c [121%Z] dropped) (Returned None) skipped /\
      returns (get c [122%Z] skipped) (Returned (Some z)) ready.

  Definition close i (out : api_result unit E) mid after :=
    match out with
    | Returned _ => after = mid
    | Raised e => BufferAccess.release access i (Some e) mid after
    end.

  Inductive final z count i ready : cell_state Z -> api_result unit E -> W -> Prop :=
  | Tested b tested dropped out mid after :
      returns (truth sm z ready) (Returned b) tested ->
      fixed (release c z None tested) dropped ->
      ending c dropped count out mid ->
      fixed (close i out mid) after ->
      final z count i ready (Stored (truth_int IsTrue b)) out after
  | TestError e failed dropped after :
      count = 1 \/ count = 2 ->
      returns (truth sm z ready) (Raised e) failed ->
      fixed (release c z (Some e) failed) dropped ->
      fixed (BufferAccess.release access i (Some e) dropped) after ->
      final z count i ready Refused (Raised e) after.

  Definition descriptor (i : issued T O B) (out : api_result unit E) :=
    finish out (Wrote (Exported i) true).

  Definition packet i flag out :=
    Answer [map_cell (λ v, inl (inl v)) (descriptor i out);
            Unchanged; map_cell (λ n, inl (inr n)) flag] out : answer output E.

  Lemma prefix_exact x z w i ready :
    prefix x z w i ready -> opened model c source x z w (slot i) ready.
  Proof.
    intros (Hr & acquired & dropped & skipped & Ha & Hdrop & Hy & Hz).
    exists acquired,dropped,skipped. split; last done. intros out mid.
    rewrite (acquire_step vm sm gm x w out mid Hr). split.
    - intros (r & H & ->). by apply Ha in H as [-> ->].
    - intros [-> ->]. exists (Returned i). split; last done. by apply Ha.
  Qed.

  Lemma predicate_exact z ready r tested :
    returns (truth sm z ready) r tested ->
    returns (advance model test z ready)
      (match r with
       | Returned b => Returned (word b,false)
       | Raised e => Raised (None,e)
       end) tested.
  Proof.
    intros Ht out mid. rewrite predicate_step. split.
    - intros (s & H & ->). by apply Ht in H as [-> ->].
    - intros [-> ->]. exists r. split; last done. by apply Ht.
  Qed.

  Theorem pinned_exact g x z w count i ready flag out after :
    prefix x z w i ready -> final z count i ready flag out after ->
    returns (parse model c (program x count) (fields g) w) (packet i flag out) after.
  Proof.
    intros Hpre Hfinal. apply prefix_exact in Hpre.
    destruct Hfinal as [b tested dropped out mid after Ht Hr Hend Hclose |
                        e failed dropped after Hcount Ht Hr Hdrop].
    - have Htest := predicate_exact _ _ _ _ Ht.
      have Hcleanup : fixed (cleanup model source (slot i) out mid) after
        by destruct out.
      have Hrun := converted_exact model c source (inr g) test _ _ _ _ _ _ _ _ _ _ _ _
        Hpre Htest Hr Hend Hcleanup.
      by destruct out.
    - exact (refused_test model c source (inr g) test x z w (slot i) ready None e
        failed dropped count after Hpre Hcount (predicate_exact _ _ _ _ Ht) Hr Hdrop).
  Qed.
End Paths.
