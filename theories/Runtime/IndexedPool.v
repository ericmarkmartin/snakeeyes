From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects CheckGraph Attributes Dispatch Methods Result
  Effects EffectTrace Integral MethodIndex IndexedInteger IndexedResult.
Require SnakeEyes.Runtime.LongObservation.

(* The source is a Unicode subclass with __index__. A replacement
   decimal worker may return that very object. The pool contains one
   canonical spelling per base and a separate exact integer. *)
Definition source := LongObservation.source.
Definition temporary := LongObservation.temporary.
Definition warning_id := LongObservation.warning_id.
Definition type_id := LongObservation.type_error_id.
Definition integer := 11%nat.
Definition binary := 13%nat.
Definition octal := 14%nat.
Definition decimal := 15%nat.
Definition hexadecimal := 16%nat.
Definition copy_id := 18%nat.
Definition formatter_id := 19%nat.
Definition radix_id := 20%nat.
Definition pool : object_heap nat :=
  <[integer := Some (LongObservation.plain 12 Ordinary)]>
  (<[12 := Some (LongObservation.plain 0 (ClassBases []))]>
  (<[17 := Some (LongObservation.plain 0 (ClassBases []))]>
    (gset_to_gmap (Some (LongObservation.plain 17 Ordinary))
      ({[binary; octal; decimal; hexadecimal]} : gset nat) ∪
     gset_to_gmap (Some (LongObservation.plain 6 Ordinary))
      ({[copy_id; formatter_id; radix_id]} : gset nat) ∪ LongObservation.pool))).

Lemma closed : heap_closed pool.
Proof. apply check_closed_exact. vm_compute. reflexivity. Qed.

Inductive replacement := Standard | AliasSource | Reject.
Record plan := Plan {
  number : Z;
  promote : bool;
  cannot_copy : bool;
  replace_on_index : replacement
}.

Inductive event :=
  | Invoke
  | Warn
  | Copy
  | Render (obj : nat) (radix : Z)
  | Invalid (radix : Z)
  | Drop (obj : nat) (indicator : option nat).
Definition history := list event.
Definition selected cfg (w : history) :=
  if existsb (λ evt, match evt with Invoke => true | _ => false end) w
  then replace_on_index cfg else Standard.

Definition attrs : attribute_model history nat unit nat := {|
  graph := λ _, pool;
  ancestors := λ _ _, [];
  descriptor := λ _ _, DescriptorSlots None None;
  plain_name := λ _ _ _, None;
  invoke_get := λ _ _ _ _ _ _, False;
  invoke_set := λ _ _ _ _ _ _ _, False;
  no_field := λ _ _ _ _ _, False;
  change_field := λ _ _ _ _ _ _, False;
  drop_replaced := λ _ _ _, False;
  general_read := λ _ _ _ _ _, False;
  general_write := λ _ _ _ _ _ _, False
|}.

Definition methods : method_model history nat unit nat := {|
  method_attrs := attrs;
  direct_plan := λ _ _ _, Some FunctionDescriptor;
  call_function := λ _ _ w out after, out = Returned temporary /\ after = w ++ [Invoke];
  drop_target := λ _ _ w after, after = w
|}.

Definition invalid (_ : nat) (w : history) err after := err = type_id /\ after = w.
Definition released obj err (w : history) after := after = w ++ [Drop obj err].
Definition copy_result cfg : api_result nat nat :=
  if cannot_copy cfg then Raised copy_id else Returned integer.
Definition warn_result cfg : api_result unit nat :=
  if promote cfg then Raised warning_id else Returned tt.

(* All integer identities in the fixture carry the configured number.
   Construction here is the exact-only service used for copying it. *)
Definition payload cfg (x : nat) :=
  if Nat.eqb x temporary || Nat.eqb x integer then Some (number cfg) else None.
Definition numbers_for cfg : integral_model history nat nat := {|
  integer_payload := λ _ x, payload cfg x;
  invoke_index := λ _ _ _ _, False;
  raise_integer := λ _, invalid source;
  build_int := λ n w out after, n = number cfg /\ out = copy_result cfg /\ after = w ++ [Copy];
  exact_integer := λ _ x, x = integer;
  boolean := λ b, if b then 22 else 21
|}.
Definition protocol cfg : index_protocol history nat nat := {|
  numbers := numbers_for cfg;
  missing_index := invalid;
  invalid_index := invalid;
  warn_subclass := λ _ w out after, out = warn_result cfg /\ after = w ++ [Warn];
  release_index := released
|}.
Definition profile cfg := through_methods methods (protocol cfg).
Definition lookup := find_special attrs index_name.
Definition answer x w : api_result nat nat * history :=
  match lookup w x with
  | None => (Raised type_id,w)
  | Some _ => (Returned temporary,w ++ [Invoke])
  end.

Lemma number_of cfg x z :
  payload cfg x = Some z -> (x = temporary \/ x = integer) /\ z = number cfg.
Proof.
  unfold payload. destruct (_ || _) eqn:Hx; last done.
  intros [= ->]. apply Bool.orb_true_iff in Hx. split; last done.
  by destruct Hx as [Hx|Hx]; apply Nat.eqb_eq in Hx; auto.
Qed.

Lemma method_answer cfg x w :
  effect_at (call_index methods (protocol cfg) x) w (answer x w).1 (answer x w).2.
Proof.
  intros out after. unfold answer. destruct (lookup w x) as [d|] eqn:Hlookup.
  - have Htarget : direct_target methods d x w = Some (Target d (Some x)).
    { rewrite /lookup /find_special /class_field in Hlookup.
      change (match pool !! x with
              | Some (Some _) => Some (Target d (Some x)) | _ => None end = Some (Target d (Some x))).
      change (graph attrs w) with pool in Hlookup.
      by destruct (pool !! x) as [[r|]|]. }
    split.
    + intros Hcall. have Hbody := known_slot Hlookup Hcall.
      have H := proj1 (direct_call methods [] d x w out after _ Htarget) Hbody.
      change (exists mid, (out = Returned temporary /\ mid = w ++ [Invoke]) /\ after = mid) in H.
      by destruct H as (mid & [-> ->] & ->).
    + intros [-> ->]. eapply Dispatch; first exact Hlookup.
      apply (proj2 (direct_call methods [] d x w _ _ _ Htarget)). by exists (w ++ [Invoke]).
  - split.
    + intros Hcall. have Hfailure := missing_slot Hlookup Hcall.
      change (exists e, out = Raised e /\ e = type_id /\ after = w) in Hfailure.
      by destruct Hfailure as (e & -> & -> & ->).
    + intros [-> ->]. eapply Missing; first exact Hlookup. done.
Qed.

Definition validated := [Invoke; Warn].
Definition stopped := validated ++ [Drop temporary (Some warning_id)].

Lemma invoked cfg :
  effect_at (call_index methods (protocol cfg) source) [] (Returned temporary) [Invoke].
Proof.
  have Hfound : lookup [] source = Some 7 by vm_compute.
  have Hanswer := method_answer cfg source [].
  by rewrite /answer Hfound in Hanswer.
Qed.

Lemma acquisition cfg :
  promote cfg = false ->
  effect_at (index (profile cfg) source) [] (Returned (temporary,number cfg)) validated.
Proof.
  intros Hpromote.
  change (effect_at (chain (call_index methods (protocol cfg) source)
    (validate_index (protocol cfg))) [] (Returned (temporary,number cfg)) validated).
  apply (chain_success_at _ _ _ _ _ _ _ (invoked cfg)).
  intros out after.
  rewrite (subclass_index (protocol cfg) temporary [Invoke] (number cfg) out after eq_refl
    ltac:(change (temporary <> integer); discriminate)).
  unfold warn_index. cbn [warn_subclass protocol]. rewrite /warn_result Hpromote.
  split.
  - intros [[-> [[_ ->] _]]|(e & mid & _ & [Hbad _] & _)]; [done|discriminate].
  - intros [-> ->]. by left.
Qed.

Lemma promoted cfg :
  promote cfg = true ->
  effect_at (index (profile cfg) source) [] (Raised warning_id) stopped.
Proof.
  intros Hpromote.
  change (effect_at (chain (call_index methods (protocol cfg) source)
    (validate_index (protocol cfg))) [] (Raised warning_id) stopped).
  apply (chain_success_at _ _ _ _ _ _ _ (invoked cfg)).
  intros out after.
  rewrite (subclass_index (protocol cfg) temporary [Invoke] (number cfg) out after eq_refl
    ltac:(change (temporary <> integer); discriminate)).
  unfold warn_index. cbn [warn_subclass protocol]. rewrite /warn_result Hpromote.
  split.
  - intros [[_ [[Hbad _] _]]|(e & mid & -> & [[= ->] ->] & ->)]; [discriminate|done].
  - intros [-> ->]. right. by exists warning_id, validated.
Qed.

Lemma copy_exact cfg w :
  effect_at (construct (base (profile cfg)) MakeInt (number cfg)) w
    (copy_result cfg) (w ++ [Copy]).
Proof.
  intros out after.
  split; first by intros [[_ H] _]. intros [-> ->]. split; first done.
  unfold copy_result. by destruct (cannot_copy cfg).
Qed.

Lemma keeps_copy cfg : preserves_copy (profile cfg).
Proof. intros tmp n mid value ready after [_ Hmade] _. exact Hmade. Qed.
