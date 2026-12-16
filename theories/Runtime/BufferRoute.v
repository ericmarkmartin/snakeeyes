From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text Conversion Attributes
  Methods Integral IndexedInteger IntegralMethods TruncMethod NumberLong LongConversion
  LongText LongBuffer BufferScene BufferCallbacks BufferCases.

(* A source-specific PyNumber_Long profile. Only the exporter is
   admitted as receiver. Its class has a release method, but no
   __trunc__ descriptor, even after the provisional object's drop. *)
Definition attrs : attribute_model scene nat unit nat := {|
  graph := heap;
  ancestors := λ _ _, [];
  Attributes.descriptor := λ _ _, DescriptorSlots None None;
  plain_name := λ _ _ _, None;
  invoke_get := λ _ _ _ _ _ _, False;
  invoke_set := λ _ _ _ _ _ _ _, False;
  no_field := λ _ _ _ _ _, False;
  change_field := λ _ _ _ _ _ _, False;
  drop_replaced := λ _ _ _, False;
  general_read := λ _ _ _ _ _, False;
  general_write := λ _ _ _ _ _ _, False
|}.
Definition methods : method_model scene nat unit nat := {|
  method_attrs := attrs;
  direct_plan := λ _ _ _, None;
  call_function := λ _ _ _ _ _, False;
  drop_target := λ _ _ _ _, False
|}.

Definition invalid (_ : nat) (w : scene) e after := e = BufferScene.type_error ∧ after = w.
Definition extract x : effect scene (nat * Z) nat :=
  match payload x with Some n => succeed (x,n) | None => reject (invalid x) end.
Definition engine := IndexedInteger integers extract (LongConversion.release integers_in_text).
Definition features (_ : scene) x f :=
  match f with
  | ExactInt => Nat.eqb x thirty_seven
  | HasInt | HasIndex => bool_decide (is_Some (payload x))
  | _ => false
  end.
Definition profile := IntegralMethods engine features (λ x, reject (invalid x))
  invalid (λ _ _ _ _, False) invalid.
Definition warning (_ : method_target nat) : effect scene unit nat := succeed tt.
Definition select w x :=
  match copied_bytes w x with Some s => Binary s | None => Exporter end.
Definition decoder := from_buffers model select (λ _ _ _ _ _, False).
Definition other := other_input methods profile warning (read_decimal decoder).
Definition convert := number_long profile other.

Lemma no_truncation w : find_special attrs trunc_name w source = None.
Proof.
  change (class_field (heap w) (λ _,[]) source trunc_name = None).
  unfold heap. by destruct (rebound w); vm_compute.
Qed.

Lemma selects_buffer w : convert source w = conversion source w.
Proof.
  unfold convert, other.
  rewrite (long_other profile _ source w eq_refl)
    (parse_when_absent methods profile warning (read_decimal decoder) source w (no_truncation w)).
  done.
Qed.

Theorem number_at k :
  effect_at (convert source) (start k) (answer k) (final k).
Proof. intros out after. rewrite selects_buffer. apply conversion_at. Qed.
