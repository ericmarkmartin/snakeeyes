From Stdlib Require Import List ZArith Bool Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text Floating DoubleText
  DoubleConversion FloatToken FloatInput FloatText FloatBuffer BufferScene BufferProxy
  BufferCallbacks.
Local Open Scope nat_scope.

(* Opaque symbolic values for this finite example. The only successful
   boxing request is the decimal token "037". This is an allocation
   policy of the example, independent of the lexical parser. *)
Inductive atom :=
| Token (data : text)
| SignedInfinity (negative : bool)
| SignedNaN (negative : bool).

Definition boxable (d : atom) :=
  match d with Token data => bool_decide (data = letters Good false) | _ => false end.

Definition box_value d w : api_result nat nat * scene :=
  if boxable d then (Returned thirty_seven,emit w Built)
  else (Raised allocation_error,emit w AllocationFailed).

Definition payload x := if Nat.eqb x thirty_seven then Some (Token (letters Good false)) else None.

Definition floats : floating_model scene nat nat atom := {|
  minus_one := Token [45%Z;49%Z];
  positive_zero := Token [48%Z];
  bound := λ _, Token [];
  float_payload := λ _, payload;
  complex_payload := λ _ _, None;
  integer_payload := λ _ _, None;
  truncate := λ _, None;
  convert_float := λ _ _ _ _,False;
  convert_long := λ _ _ _ _,False;
  try_complex := λ _ _ _ _,False;
  construct := λ request w out after, match request with
    | BoxFloat d => (out,after) = box_value d w
    | _ => False
    end;
  Floating.parse := λ _ _ out _, match out with
    | Returned y => y = thirty_seven | Raised e => e ∈ constants end;
  get_info := λ _ _ _,False;
  info_fields := λ _ _ _ _,False
|}.

Definition failed (p : problem nat) w e after :=
  match p with
  | BadNumber _ => e = syntax_error ∧ after = emit w BadLiteral
  | _ => False
  end.

Definition backend : DoubleConversion.conversion scene nat nat atom.
Proof.
  refine {| DoubleConversion.floats := floats;
    classify := λ d, match d with
      | Token _ => Finite | SignedInfinity neg => Infinity neg | SignedNaN neg => NotANumber neg end;
    infinity := SignedInfinity; nan := SignedNaN; rounded := Token;
    generate := λ _ _, Digits false [] 0;
    exception_class := λ _ _,False;
    report := failed |}; try done.
  { intros raw. by left. }
  intros d r opts _ _ _. split; first constructor. split; first (cbn; lia).
  apply Z.le_max_l.
Defined.

Lemma box_known d w :
  effect_at (build floats (BoxFloat d)) w (box_value d w).1 (box_value d w).2.
Proof.
  change (effect_at (λ w out after, (out,after) = box_value d w ∧
    match out with Returned x => payload x = Some d | Raised _ => True end)
    w (box_value d w).1 (box_value d w).2).
  intros out after. split; first by intros [He _]; rewrite -He.
  intros [-> ->]. split; first by destruct (box_value d w).
  unfold box_value. destruct d as [s|neg|neg]; try done.
  cbn [boxable]. destruct (bool_decide (s = letters Good false)) eqn:H; last done.
  by apply bool_decide_eq_true in H as ->.
Qed.

(* Repr sees the original object. While its export remains registered
   the callback can mutate its bytes and change the class method used
   to notify release. A rendering exception can replace the ValueError. *)
Definition render_error k := match k with Malformed => worker_error | _ => value_error end.
Definition rendered x old w :=
  let source_arg := Nat.eqb x source in
  let bytes := if source_arg then firstn 8 (visible w) else [] in
  Scene (policy w) (opened w) (source_arg || mutated w) (source_arg || rebound w)
    (history w ++ [BufferScene.Invalid bytes old]).

Definition render x old w e after :=
  e = render_error (policy w) /\ after = rendered x old w.

Lemma rendered_graph x old w :
  GraphEdit.graph_edit (heap w) (heap (rendered x old w)).
Proof.
  rewrite /heap /rendered. cbn [rebound]. destruct (Nat.eqb x source).
  - apply change_release.
  - apply GraphEdit.SameGraph.
Qed.

Lemma rendered_table x old w : table (rendered x old w) = table w.
Proof. reflexivity. Qed.

Lemma render_live w :
  render_error (policy w) ∈ constants.
Proof. destruct (policy w); unfold render_error, constants; set_solver. Qed.

(* A scratch token can be freshly allocated for every marked input.
   It has no effect on the externally visible scene. *)
Definition reader (R : Type) := ScalarInput (R:=R) backend
  (λ _ w out after, (∃ tmp, out = Returned tmp) ∧ after = w)
  (λ _ _ w after, after = w) render.

Definition exports R := ExportInput (reader R) interface byte_model image
  (λ _ _ w e after, e = type_error ∧ after = emit w Refusal)
  (λ x err w after, after = emit w (Dropped x err)).

Definition model R := from_exports (exports R) (λ _ _,DecimalSurface.Exporter)
  (λ _ _ _ _ _, False).

Lemma selected R x : read_float (model R) x = export_float (exports R) x.
Proof. reflexivity. Qed.

Lemma scratch_stable R : stable (reader R).
Proof. by intros tmp y d err w after H ->. Qed.
Lemma close_stable R : FloatBuffer.close_stable (exports R).
Proof. by intros i y d w after H _. Qed.
Lemma drop_stable R : FloatBuffer.drop_stable (exports R).
Proof. by intros y d tmp w after H _. Qed.

Lemma values R : buffer_values (model R).
Proof.
  exact (export_values (exports R) (λ _ _,DecimalSurface.Exporter) (λ _ _ _ _ _,False)
    (scratch_stable R) (close_stable R) (drop_stable R)).
Qed.
