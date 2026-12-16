From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects CheckGraph Attributes Dispatch Methods Result
  Effects EffectTrace Integral IntegerWidths MethodIndex IndexedInteger LongOrder.

(* An __index__ method returns an integer subclass. It can be rejected
   at the warning stage, or survive until the ABI range check. *)
Inductive event :=
| IndexCall
| Warn
| OverflowError
| Drop (obj : nat) (indicator : option nat).

Definition history := list event.
Definition source := 3%nat.
Definition temporary := 4%nat.
Definition overflow_id := 5%nat.
Definition warning_id := 9%nat.
Definition type_error_id := 10%nat.
Definition plain (cls : nat) k := ObjectRecord cls k ∅ [].
Definition pool : object_heap nat :=
  <[source := Some (plain 1 Ordinary)]>
  (<[temporary := Some (plain 2 Ordinary)]>
  (<[7 := Some (plain 8 Ordinary)]>
  (<[1 := Some (put_attribute (plain 0 (ClassBases [])) index_name 7)]>
  (<[0 := Some (plain 0 (ClassBases []))]>
  (<[2 := Some (plain 0 (ClassBases []))]>
  (<[6 := Some (plain 0 (ClassBases []))]>
  (<[8 := Some (plain 0 (ClassBases []))]>
    (gset_to_gmap (Some (plain 6 Ordinary))
      ({[overflow_id; warning_id; type_error_id]} : gset nat))))))))).

Lemma pool_closed : heap_closed pool.
Proof. apply check_closed_exact. vm_compute. reflexivity. Qed.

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
  call_function := λ _ _ w out after, out = Returned temporary /\ after = w ++ [IndexCall];
  drop_target := λ _ _ w after, after = w
|}.

Definition invalid (_ : nat) (w : history) e after := e = type_error_id /\ after = w.
Definition released obj err (w : history) after := after = w ++ [Drop obj err].
Definition signal (w : history) e after := e = overflow_id /\ after = w ++ [OverflowError].

(* The observation fixture exercises only extraction and reporting.
   Object construction and other integer operations are outside its domain. *)
Definition numbers_for (n : Z) : integral_model history nat nat := {|
  integer_payload := λ _ x, if Nat.eqb x temporary then Some n else None;
  invoke_index := λ _ _ _ _, False;
  raise_integer := λ why, match why with OutsideRange => signal | ExpectedInt => invalid source end;
  build_int := λ _ _ _ _, False;
  exact_integer := λ _ _, False;
  boolean := λ b, if b then 12 else 11
|}.

Definition warning_result (promote : bool) : api_result unit nat :=
  if promote then Raised warning_id else Returned tt.

Definition protocol n promote : index_protocol history nat nat := {|
  numbers := numbers_for n;
  missing_index := invalid;
  invalid_index := invalid;
  warn_subclass := λ _ w out after, out = warning_result promote /\ after = w ++ [Warn];
  release_index := released
|}.

Definition profile n promote := through_methods methods (protocol n promote).
Definition lookup := find_special attrs index_name.
Definition answer x w : api_result nat nat * history :=
  match lookup w x with
  | None => (Raised type_error_id, w)
  | Some _ => (Returned temporary, w ++ [IndexCall])
  end.

Lemma method_answer n promote x w :
  effect_at (call_index methods (protocol n promote) x) w (answer x w).1 (answer x w).2.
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
      change (exists mid, (out = Returned temporary /\ mid = w ++ [IndexCall]) /\ after = mid) in H.
      by destruct H as (mid & [-> ->] & ->).
    + intros [-> ->]. eapply Dispatch; first exact Hlookup.
      apply (proj2 (direct_call methods [] d x w _ _ _ Htarget)). by exists (w ++ [IndexCall]).
  - split.
    + intros Hcall. have Hfailure := missing_slot Hlookup Hcall.
      change (exists e, out = Raised e /\ e = type_error_id /\ after = w) in Hfailure.
      by destruct Hfailure as (e & -> & -> & ->).
    + intros [-> ->]. eapply Missing; first exact Hlookup. done.
Qed.

Definition validated := [IndexCall; Warn].
Definition observed err := validated ++ [Drop temporary err].

Lemma invoke n promote :
  effect_at (call_index methods (protocol n promote) source) [] (Returned temporary) [IndexCall].
Proof.
  have Hfound : lookup [] source = Some 7 by vm_compute.
  have Hanswer := method_answer n promote source [].
  by rewrite /answer Hfound in Hanswer.
Qed.

Lemma validated_index n :
  effect_at (index (profile n false) source) [] (Returned (temporary,n)) validated.
Proof.
  change (effect_at (chain (call_index methods (protocol n false) source)
      (validate_index (protocol n false))) [] (Returned (temporary,n)) validated).
  apply (chain_success_at _ _ _ _ _ _ _ (invoke n false)).
  intros out after.
  rewrite (subclass_index (protocol n false) temporary [IndexCall] n out after eq_refl (λ H, H)).
  change ((out = Returned (temporary,n) /\ (@Returned unit nat tt = Returned tt /\ after = validated) /\
         Some n = Some n) \/
      (exists e mid, out = Raised e /\ (Raised e = Returned tt /\ mid = validated) /\
        after = mid ++ [Drop temporary (Some e)]) <-> out = Returned (temporary,n) /\ after = validated).
  split.
  - intros [[-> [[_ ->] _]]|(e & mid & _ & [Hbad _] & _)]; [done|discriminate].
  - intros [-> ->]. by left.
Qed.

Lemma rejected_index n :
  effect_at (index (profile n true) source) [] (Raised warning_id) (observed (Some warning_id)).
Proof.
  change (effect_at (chain (call_index methods (protocol n true) source)
      (validate_index (protocol n true)))
    [] (Raised warning_id) (observed (Some warning_id))).
  apply (chain_success_at _ _ _ _ _ _ _ (invoke n true)).
  intros out after.
  rewrite (subclass_index (protocol n true) temporary [IndexCall] n out after eq_refl (λ H, H)).
  change ((out = Returned (temporary,n) /\ (Returned tt = Raised warning_id /\ after = validated) /\
         Some n = Some n) \/
      (exists e mid, out = Raised e /\ (@Raised unit nat e = Raised warning_id /\ mid = validated) /\
        after = mid ++ [Drop temporary (Some e)]) <-> out = Raised warning_id /\ after = observed (Some warning_id)).
  split.
  - intros [[_ [[Hbad _] _]]|(e & mid & -> & [[= ->] ->] & ->)]; [discriminate|done].
  - intros [-> ->]. right. by exists warning_id, validated.
Qed.

Definition overflow_trace order :=
  match order with
  | ReleaseFirst => observed None ++ [OverflowError]
  | ReportFirst => validated ++ [OverflowError; Drop temporary (Some overflow_id)]
  end.

Lemma fitting_trace order n :
  in_field true 64 n ->
  effect_at (signed (profile n false) order source) [] (Returned n) (observed None).
Proof.
  intros Hfit. change (effect_at (chain (index (profile n false) source)
    (finish (profile n false) order)) [] (Returned n) (observed None)).
  apply (chain_success_at _ _ _ _ _ _ _ (validated_index n)).
  intros [z|e] after.
  - rewrite finish_returned. split; [by intros [-> [_ ->]]|by intros [[= ->] ->]].
  - rewrite finish_raised. split; [intros [Hbad _]; contradiction|intros [Hbad _]; discriminate].
Qed.

Lemma large_trace order n :
  ~in_field true 64 n ->
  effect_at (signed (profile n false) order source) [] (Raised overflow_id) (overflow_trace order).
Proof.
  intros Hbad. change (effect_at (chain (index (profile n false) source)
    (finish (profile n false) order))
    [] (Raised overflow_id) (overflow_trace order)).
  apply (chain_success_at _ _ _ _ _ _ _ (validated_index n)).
  intros [z|e] after.
  - rewrite finish_returned. split; [intros [_ [Hfit _]]; contradiction|intros [H _]; discriminate].
  - rewrite finish_raised. destruct order.
    + change ((~ in_field true 64 n /\
        exists u, u = observed None /\ (e = overflow_id /\ after = u ++ [OverflowError])) <->
          @Raised Z nat e = Raised overflow_id /\ after = overflow_trace ReleaseFirst).
      split; first by intros [_ [u [-> [-> ->]]]].
      intros [[= ->] ->]. split; first done. by exists (observed None).
    + change ((~ in_field true 64 n /\
        exists u, (e = overflow_id /\ u = validated ++ [OverflowError]) /\
          after = u ++ [Drop temporary (Some e)]) <->
          @Raised Z nat e = Raised overflow_id /\ after = overflow_trace ReportFirst).
      split; first by intros [_ [u [[-> ->] ->]]].
      intros [[= ->] ->]. split; first done. by exists (validated ++ [OverflowError]).
Qed.

Lemma warning_trace order n :
  effect_at (signed (profile n true) order source) [] (Raised warning_id)
    (observed (Some warning_id)).
Proof.
  change (effect_at (chain (index (profile n true) source) (finish (profile n true) order)) [] (Raised warning_id) (observed (Some warning_id))).
  by apply chain_error_at, rejected_index.
Qed.

(* Passing the subclass directly uses its stored payload. Even when the
   warning policy is strict there is no index call and no temporary. *)
Lemma direct_trace order n promote :
  ~in_field true 64 n ->
  effect_at (signed (profile n promote) order temporary) []
    (Raised overflow_id) [OverflowError].
Proof.
  intros Hlarge [z|e] after.
  - change (in_range_or_raise (profile n promote) true 64 n [] (Returned z) after <->
      @Returned Z nat z = Raised overflow_id /\ after = [OverflowError]).
    rewrite range_returned. split; [intros [Hfit _]; contradiction|intros [H _]; discriminate].
  - change (in_range_or_raise (profile n promote) true 64 n [] (Raised e) after <->
      @Raised Z nat e = Raised overflow_id /\ after = [OverflowError]).
    rewrite range_raised. split; [by intros [_ [-> ->]]|by intros [[= ->] ->]].
Qed.

Theorem different_observation n :
  ~in_field true 64 n -> ~covers_failures (profile n false) source [].
Proof.
  intros Hbad Hcover. have Hnarrow := proj2 (narrow_iff _ _ _) Hcover.
  have Hreport := proj2 (large_trace ReportFirst n Hbad (Raised overflow_id)
    (overflow_trace ReportFirst)) (conj eq_refl eq_refl).
  apply signed_long_long in Hreport. apply Hnarrow in Hreport. apply signed_long in Hreport.
  apply (large_trace ReleaseFirst n Hbad) in Hreport. destruct Hreport as [_ H]. discriminate.
Qed.
