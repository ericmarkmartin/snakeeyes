From iris.base_logic.lib Require Import ghost_var.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Attributes Result Effects Length Truth Methods MethodTruth.
From SnakeEyes.Iris Require Import Ownership Contract Effects Size Truth Attributes Methods.
From SnakeEyes.Iris Require Import Allocation Collection Tracing GraphBootstrap MethodTruth.

(* A two-state model of one receiver. Class 0 defines __len__ and
   __bool__. Receiver 1 also has an instance attribute named __bool__
   referring to function 3. The first class method, function 2, replaces
   itself with function 3 and returns False. Function 3 returns True.
   Objects 4 and 5 represent False and True, respectively. *)
Definition switch_method (w : bool) := if w then 3 else 2.
Definition switch_value (w : bool) := if w then 5 else 4.
Definition switch_plain := initial_record 0 Ordinary.
Definition switch_instance := put_attribute switch_plain bool_name 3.
Definition switch_initial := put_attribute
  (put_attribute (initial_record 0 (ClassBases [])) length_name 3) bool_name 2.
Definition switch_class (w : bool) :=
  if w then put_attribute switch_initial bool_name 3 else switch_initial.

Definition switch_heap (w : bool) : object_heap nat :=
  <[0 := Some (switch_class w)]> (<[1 := Some switch_instance]>
    (<[2 := Some switch_plain]> (<[3 := Some switch_plain]>
      (<[4 := Some switch_plain]> (<[5 := Some switch_plain]> ∅))))).

Definition switch_roots : gmultiset nat := {[+ 1 +]} ⊎ {[+ 4 +]} ⊎ {[+ 5 +]}.

Lemma switch_valid : heap_closed (switch_heap false).
Proof.
  have Hzero : is_class (switch_heap false) 0 by exists switch_initial, [].
  have Hplain : record_valid (switch_heap false) switch_plain by apply initial_record_valid.
  have Hthree : live (switch_heap false) 3 by exists switch_plain.
  intros x d Hx.
  have Hrecords : d = switch_initial \/ d = switch_instance \/ d = switch_plain.
  { rewrite /object_at /switch_heap !lookup_insert_Some lookup_empty in Hx.
    change (switch_class false) with switch_initial in Hx. naive_solver. }
  destruct Hrecords as [->|[->| ->]]; last done.
  - apply put_attribute_valid; first by exists switch_plain.
    apply put_attribute_valid; first done. apply initial_record_valid; first done.
    intros x'. by rewrite elem_of_nil.
  - by apply put_attribute_valid.
Qed.

(* The example supports just these two direct method calls. Other
   attribute operations are outside its domain. *)
Definition switch_attrs : attribute_model bool nat unit unit := {|
  graph := switch_heap;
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

Definition switch_model : method_model bool nat unit unit := {|
  method_attrs := switch_attrs;
  direct_plan := λ _ f x, if decide ((f = 2 \/ f = 3) /\ x = 1)
    then Some FunctionDescriptor else None;
  call_function := λ f args _ out after,
    args = [1] /\ (f = 2 /\ out = Returned 4 \/ f = 3 /\ out = Returned 5) /\ after = true;
  drop_target := λ _ _ w after, after = w
|}.

Definition switch_protocol : boolean_protocol bool nat unit := {|
  exact_boolean := λ _ value, match value with 4 => Some false | 5 => Some true | _ => None end;
  wrong_boolean := λ _ w _ after, after = w;
  drop_boolean_result := λ _ _ w after, after = w
|}.

Definition switch_length (value : nat) : effect bool (length_value 1%Z) unit :=
  if decide (value = 5) then succeed (@make_length 1%Z 1%Z (ltac:(lia)))
  else reject (λ w _ after, after = w).

Definition switch_truth := method_truth switch_model switch_protocol length_name 1%Z switch_length.

Lemma switch_lookup w :
  find_special switch_attrs bool_name w 1 = Some (switch_method w) /\
  find_special switch_attrs length_name w 1 = Some 3 /\
  field_at (switch_heap w) 1 bool_name = Some 3 /\
  direct_target switch_model (switch_method w) 1 w =
    Some (Target (switch_method w) (Some 1)).
Proof. destruct w; by repeat split. Qed.

(* Both directions matter. A unique answer without a realizable
   invocation could be obtained from an inconsistent callback model. *)
Lemma switch_call w out after :
  switch_truth 1 w out after <-> out = Returned w /\ after = true.
Proof.
  destruct (switch_lookup w) as (Hfound & _ & _ & Htarget).
  rewrite /switch_truth (bool_selected switch_model switch_protocol length_name
    1%Z switch_length w 1 (switch_method w) out after Hfound).
  split.
  - apply (exact_method_bool _ _ _ _ _ _ (switch_value w) true _ true _ Htarget).
    + intros result last (_ & [[Hf ->]|[Hf ->]] & ->); destruct w; try discriminate; done.
    + by destruct w.
    + by intros next.
    + by intros next.
  - intros [-> ->]. apply method_bool_returned.
    exists (Target (switch_method w) (Some 1)), w, (switch_value w), true, true.
    rewrite /prepare_target Htarget. split; first done.
    split; last by destruct w. split; first done. split; last done.
    destruct w; [by right|by left].
Qed.


Section Switching.
  Context `{!objectsG Σ nat, !ghost_varG Σ bool}.
  Implicit Types (γ : object_names) (δ : gname) (w : bool) (roots : gmultiset nat).

  Definition switch_target w := Target (switch_method w) (Some 1).

  Lemma switch_capture γ w :
    object_store γ (switch_heap w) switch_roots ==∗
    object_store γ (switch_heap w) (add_target switch_roots (switch_target w)) ∗
    target_refs γ (switch_target w).
  Proof.
    iIntros "Hs". iApply (root_target with "Hs").
    split; [exists switch_plain; by destruct w|by exists switch_instance].
  Qed.

  Lemma switch_body γ w roots :
    object_store γ (switch_heap w) roots -∗ object_fact γ 0 1 (switch_class w) ==∗
    object_store γ (switch_heap true) roots ∗ object_fact γ 0 1 (switch_class true).
  Proof.
    iIntros "Hs Hc". destruct w; first by iFrame.
    iMod (object_put_attribute _ _ _ _ _ bool_name 3 with "Hs Hc") as "[Hs $]".
    { by exists switch_plain. }
    iEval (rewrite /switch_heap insert_insert_eq) in "Hs". done.
  Qed.

  (* The held target is still rooted after the class edge to function 2
     has gone. Result validation occurs before either target root is
     released. All temporary roots are returned, with multiplicities. *)
  Lemma switch_resources γ w :
    object_store γ (switch_heap w) switch_roots -∗ object_fact γ 0 1 (switch_class w) ==∗
    object_store γ (switch_heap true) switch_roots ∗ object_fact γ 0 1 (switch_class true) ∗
    ⌜switch_method w ∈ add_target switch_roots (switch_target w) /\
      live (switch_heap true) (switch_method w) /\
      exact_boolean switch_protocol true (switch_value w) = Some w⌝.
  Proof.
    iIntros "Hs Hc".
    iMod (switch_capture with "Hs") as "[Hs [Hf Hx]]".
    iMod (switch_body with "Hs Hc") as "[Hs $]".
    iDestruct (root_present with "Hs Hf") as %Hpresent.
    iDestruct (root_live with "Hs Hf") as %Hlive.
    iMod (root_acquire _ _ _ (switch_value w) with "Hs") as "[Hs Hv]".
    { exists switch_plain. by destruct w. }
    iMod (release_added with "Hs Hv") as "Hs".
    iMod (release_added_target with "Hs [$Hf $Hx]") as "$".
    iModIntro. iPureIntro. split; first exact Hpresent. split; first exact Hlive. by destruct w.
  Qed.

  Definition switch_runtime γ δ w (err : option unit) : iProp Σ :=
    (⌜err = None⌝ ∗ ghost_var δ (1/2) w ∗ object_store γ (switch_heap w) switch_roots ∗
      object_fact γ 0 1 (switch_class w))%I.

  Definition switch_receiver γ (_ : unit) (x : nat) : iProp Σ :=
    (⌜x = 1⌝ ∗ root γ x)%I.

  (* The operational state is one bit. Read the old bit, set it to
     true and return the old value. The interpretation owns the other
     half and connects that operation to graph and dispatch semantics. *)
  Definition switch_entry δ : binding Σ unit (api_result bool unit).
  Proof.
    refine {| run := λ _ Φ, (∀ w, ghost_var δ (1/2) w -∗
      |==> ghost_var δ (1/2) true ∗ Φ (Returned w))%I |}.
    iIntros (u Φ Ψ) "H Hk". iIntros (w) "Hbit". iMod ("H" with "Hbit") as "[$ H]".
    iModIntro. by iApply "Hk".
  Defined.

  Lemma switch_implementation γ δ :
    ⊢ generic_truth_spec (method_slots switch_model length_name)
      (method_bool switch_model switch_protocol) (method_length switch_model 1%Z switch_length)
      (switch_runtime γ δ) (switch_receiver γ) (switch_entry δ).
  Proof.
    iIntros "!>" (p x w) "[%Hx Hx] (_ & Hflag & Hs & Hc)". iIntros (bit) "Hbit". subst x.
    iDestruct (ghost_var_agree with "Hflag Hbit") as %<-.
    iMod (switch_resources with "Hs Hc") as "(Hs & Hc & _)".
    iMod (ghost_var_update_halves true with "Hflag Hbit") as "[Hflag $]".
    iModIntro. iExists true. iFrame. iSplit; last done.
    iPureIntro. by apply switch_call.
  Qed.

  (* The client uses only the generic method-level contract. Its
     second query runs in the world left by the first one. *)
  Lemma switch_client γ δ entry :
    generic_truth_spec (method_slots switch_model length_name)
      (method_bool switch_model switch_protocol) (method_length switch_model 1%Z switch_length)
      (switch_runtime γ δ) (switch_receiver γ) entry -∗
    switch_receiver γ tt 1 -∗ switch_runtime γ δ false None -∗
    run entry tt (λ first, run entry tt (λ second,
      ⌜first = Returned false /\ second = Returned true⌝ ∗
      switch_receiver γ tt 1 ∗ switch_runtime γ δ true None))%I.
  Proof.
    iIntros "#Hspec Hx Hw".
    iApply (run_unary with "Hspec Hx Hw"). iIntros (first state Hfirst) "Hx Hw".
    apply switch_call in Hfirst as [-> ->].
    iApply (run_unary with "Hspec Hx Hw"). iIntros (second final Hsecond) "Hx Hw".
    apply switch_call in Hsecond as [-> ->]. by iFrame.
  Qed.

  Example switching_methods :
    ⊢ |==> ∃ γ δ,
      switch_runtime γ δ true None ∗ ghost_var δ (1/2) true ∗
      root γ 1 ∗ root γ 4 ∗ root γ 5 ∗
      ⌜switch_truth 1 false (Returned false) true /\ switch_truth 1 true (Returned true) true⌝.
  Proof.
    iMod (bootstrap_graph (switch_heap false) switch_roots switch_valid) as
      (γ) "([Hs Hfacts] & _ & Hrs)".
    { intros x. rewrite /switch_roots !gmultiset_elem_of_disj_union
        !gmultiset_elem_of_singleton. intros [[->| ->]| ->].
      - by exists switch_instance.
      - by exists switch_plain.
      - by exists switch_plain. }
    iEval (rewrite /switch_roots !big_sepMS_disj_union !big_sepMS_singleton) in "Hrs".
    iDestruct "Hrs" as "[[Hx Hfalse] Htrue]".
    iEval (rewrite /group_facts) in "Hfacts".
    iDestruct (big_sepM_lookup _ _ 0 (switch_class false) with "Hfacts") as "Hc"; first done.
    iMod (ghost_var_alloc false) as (δ) "[Ha Hb]".
    iPoseProof (switch_implementation γ δ) as "#Hspec".
    iPoseProof (switch_client γ δ (switch_entry δ) with "Hspec [Hx] [Hs Hc Ha]") as "H".
    { by iFrame. }
    { by iFrame. }
    iMod ("H" $! false with "Hb") as "[Hb H]".
    iMod ("H" $! true with "Hb") as "(Hb & _ & [_ Hx] & Hw)".
    iModIntro. iExists γ, δ. iFrame. iPureIntro. split; by apply switch_call.
  Qed.
End Switching.
