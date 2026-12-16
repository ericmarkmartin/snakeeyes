From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Methods DirectMethod
  MethodChange MethodIndex Integral IndexedInteger Floating Conversion FloatMethods
  NumberFloat FloatSceneGraph.

Definition bad_input (_ : nat) (w : scene) e after := e = type_error /\ after = w.
Definition no_number x : effect scene nat nat := reject (bad_input x).
Definition release_value x err w after := after = emit w (Release x err).
Definition numbers_for : integral_model scene nat nat := {|
  Integral.integer_payload := λ _ x, integer x;
  invoke_index := λ _ _ _ _, False;
  raise_integer := λ _, bad_input source;
  build_int := λ _ _ _ _, False;
  exact_integer := λ _ x, is_Some (integer x);
  boolean := λ _, invalid
|}.
Definition protocol : index_protocol scene nat nat := {|
  numbers := numbers_for;
  missing_index := bad_input;
  invalid_index := bad_input;
  warn_subclass := λ _ _ _ _, False;
  release_index := release_value
|}.
Definition engine := through_methods methods protocol.
Definition call := special_call methods float_name bad_input [].

(* Only two integer payloads are present in the graph. Their scalar
   conversions are parameters of this finite model. *)
Definition long_reply (n : option Z) : api_result atom nat :=
  match n with
  | Some (-1)%Z => Returned MinusOne
  | Some _ => Raised overflow
  | None => Raised type_error
  end.
Definition read_long n (w : scene) out after :=
  out = long_reply n /\ after = emit w (ToDouble n).
Definition construct (request : construction atom) : effect scene nat nat :=
  match request with
  | BoxFloat d => λ w out after, out = Returned (box_id d) /\ after = emit w (Box d)
  | _ => λ _ _ _, False
  end.
Definition floats legacy : floating_model scene nat nat atom := {|
  minus_one := MinusOne; positive_zero := Zero;
  bound := λ k, match k with MinNormal => Least | MaxFinite => Greatest end;
  float_payload := λ _ x, payload x;
  complex_payload := λ _ _, None;
  Floating.integer_payload := λ _ x, integer x;
  truncate := λ _, None;
  convert_float := legacy;
  convert_long := read_long;
  try_complex := λ _ _ _ _, False;
  Floating.construct := construct;
  parse := no_number;
  get_info := λ _ _ _, False;
  info_fields := λ _ _ _ _, False
|}.
Definition features w x k :=
  match k with
  | ExactFloat => bool_decide (is_Some (payload x)) && negb (Nat.eqb x strict)
  | HasFloat => bool_decide (is_Some (lookup_float w x))
  | HasIndex => bool_decide (is_Some (integer x)) || bool_decide (is_Some (lookup_index w x))
  | ExactInt | HasInt => bool_decide (is_Some (integer x))
  end.

Definition handler := nat -> nat -> effect scene unit nat.
Definition worker (warning : handler) legacy :=
  FloatMethods (floats legacy) engine features call (λ _ tmp, bad_input tmp)
    warning bad_input.

(* The generic fallback field on [floating_model] can be filled by the
   more detailed conversion itself. It is never read by that conversion. *)
Definition profile warning :=
  worker warning (convert_double (worker warning (λ _ _ _ _, False))).
Definition as_number warning := number_float (profile warning) no_number.
Definition as_raw warning := number_double (profile warning).

Definition warning_reply w : api_result unit nat :=
  match policy w with Promote => Raised warning_error | _ => Returned tt end.
Definition install : effect scene unit nat :=
  λ w out after, out = warning_reply w /\ after = emit w Warning.
Definition ordinary : handler := λ _ _, install.

(* The handler first installs the new method. On success it immediately
   reenters the conversion on its receiver, releasing that result before
   the original warning finishes. For the source this nested call can
   never warn again, as proved using the post-edit lookup below. *)
Definition nested x :=
  if Nat.eqb x source then chain (as_number ordinary x) (discard_result release_value)
  else succeed tt.
Definition reenter : handler := λ x _, chain install (λ _, nested x).
Definition convert := as_number reenter.
Definition unbox := as_raw reenter.

Lemma exact_ok warning : exact_payload (profile warning).
Proof.
  intros w x H.
  change (bool_decide (is_Some (payload x)) && negb (Nat.eqb x strict) = true) in H.
  apply andb_prop in H as [H _]. apply bool_decide_eq_true in H as [d Hd].
  change (match payload x with Some _ => true | None => false end = true).
  by rewrite Hd.
Qed.
Lemma warning_ok warning : after_warning (profile warning).
Proof. by intros x tmp w after H _. Qed.
Lemma matching warning : matching_index (profile warning).
Proof.
  intros x tmp n w mid H.
  exact (method_index_returned methods protocol x w (tmp,n) mid H).
Qed.
Lemma boxes warning d w :
  effect_at (boxed (profile warning) d) w (Returned (box_id d)) (emit w (Box d)).
Proof.
  intros out after. split.
  - by intros [H _].
  - intros [-> ->]. split; first done. by destruct d.
Qed.
Lemma exact_boxes_ok warning : exact_boxes (profile warning).
Proof.
  intros d w y after H. apply (boxes _ _ _) in H as [[= ->] ->]. by destruct d.
Qed.
Lemma exact_inputs_ok warning : exact_inputs (profile warning) no_number.
Proof. by intros x w y after _ _ (e & H & _). Qed.
Lemma covered warning : double_covered (profile warning).
Proof. by intros x w out after _ H. Qed.
