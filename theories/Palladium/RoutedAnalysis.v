From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Interop NativeExamples.
From SnakeEyes.Palladium Require Import ExpressionFrame FrameChecked SortCheck
  CallbackFrames RoutedField.

(* A change of implementation cannot mask an existing Python body
   whose checked lowering fails on its reachable argument count. *)
Lemma inserted_analysis {W Id Frame}
    (choose : Id -> list Id -> W -> destination Frame callback)
    (bodies : Frame -> expression_body string Id) code enabled :
  (∀ f xs w key, PythonCallbacks.select choose enabled f xs w = PythonFrame key ->
    is_Some (analyze_frame (PythonCallbacks.extend bodies code key) (length xs))) <->
  (∀ f xs w key, choose f xs w = PythonFrame key ->
    is_Some (analyze_frame (bodies key) (length xs))).
Proof.
  split.
  - intros Ha f xs w key H. exact (Ha f xs w (inl key)
      (PythonCallbacks.preserved choose enabled f xs w key H)).
  - intros Ha f xs w [key|tag] H.
    + apply PythonCallbacks.existing in H. exact (Ha _ _ _ _ H).
    + apply PythonCallbacks.inserted in H as (x & -> & _).
      destruct tag; by eexists; reflexivity.
Qed.

Import FieldDispatch.
Lemma routed_analyzed f xs w key :
  select f xs w = PythonFrame key -> is_Some (analyze_frame (bodies key) (length xs)).
Proof.
  unfold select. case_bool_decide as Hmain; last by case_bool_decide.
  destruct Hmain as [_ ->]. intros _. by exists ops.
Qed.

Example routed_needs_lookup : check_frame body (length inputs) = false.
Proof. done. Qed.
