From Stdlib Require Import List ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text TupleView ParseArgs ParseKeywords
  ParseUnits SparsePinned KeywordCode KeywordScan KeywordEvaluate KeywordFinalizer KeywordFrames.

(* Passing a null keyword handle differs from passing the graph's
   dictionary, which might contain entries not visible in this call. *)
Definition keywords_of (provided : bool) :=
  if provided then Some dictionary else None.
Definition count_of (provided : bool) w :=
  if provided then length (rows w) else 0.
Definition arguments provided w :=
  (default [] (read_tuple (heap w) tuple),count_of provided w).
Definition positional_only := compile limits sparse_names [exporter] 0.

Definition untouched : answer value nat :=
  Answer [Stored Ticket; Unchanged; Unchanged] (Returned tt).
Definition issued_after w := note (Drop exporter) (note Acquire w).

Lemma no_search :
  positional_only = Positional exporter Done.
Proof. done. Qed.

Lemma none_safe w :
  safe (units model) (controls model) allowed positional_only specification w.
Proof. apply checks_exact. done. Qed.

Lemma none_exact w r after :
  parse (units model) (controls model) positional_only specification w r after <->
    r = untouched /\ after = issued_after w.
Proof.
  rewrite (run_exact model positional_only specification w (enough limits sparse_names [exporter] 0)).
  destruct w as [how [] log]; done.
Qed.
