From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace CodeNames Interop.
From SnakeEyes.Iris Require Import Ownership Allocation.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionOwnership
  ExpressionBoundary ExpressionTyping ExpressionFrame ExpressionEntry FrameOpenTyping
  FrameChain FrameBody RecursiveModel RecursiveBody.

Section Graph.
  Variable w : descent.
  Local Notation h := (next_heap w).

  Lemma next_extra_valid refs :
    Forall (live h) refs -> record_valid h (ObjectRecord 0 Ordinary ∅ refs).
  Proof.
    have Hmeta : is_class h 0 by exists next_meta, [].
    intros Hlive. split.
    - intros x [[<-|[]]|[(key & Hkey)|[Hx|[]]]].
      + by apply live_class.
      + simpl in Hkey. by rewrite lookup_empty in Hkey.
      + by eapply Forall_forall.
    - by intros x [<-|[]].
  Qed.

  Lemma next_closed : heap_closed h.
  Proof.
    have Hmeta : is_class h 0 by exists next_meta, [].
    have Hclass : is_class h 1 by exists next_class, [].
    intros x d Hx. rewrite /object_at /next_heap !lookup_insert_Some
      lookup_gset_to_gmap_Some in Hx.
    repeat destruct Hx as [[_ [= <-]]|[_ Hx]].
    - apply initial_record_valid; first done. intros y. by rewrite elem_of_nil.
    - apply put_attribute_valid; first by exists next_descriptor.
      apply initial_record_valid; first done. intros y. by rewrite elem_of_nil.
    - apply put_attribute_valid; first by exists next_object. by apply initial_record_valid.
    - apply next_extra_valid. constructor; [by exists next_code|done].
    - apply next_extra_valid. constructor; first by exists next_function.
      constructor; first by exists next_object. constructor; [by exists next_object|done].
    - apply next_extra_valid. constructor; [by exists next_tuple|done].
    - apply initial_record_valid; first done. intros y Hy.
      change (y ∈ [6]) in Hy. apply list_elem_of_singleton in Hy as ->. by exists next_object.
    - have -> : d = next_object by naive_solver. by apply initial_record_valid.
  Qed.

  Lemma next_pool_live : Forall (live h) (body_roots (next_bodies tt)).
  Proof.
    constructor; first by exists next_code.
    exact (code_table_live _ _ _ _ _ next_closed (next_table w)).
  Qed.

  Lemma next_callable_live : live h (next_callable w).
  Proof.
    destruct w as [|[|n] []]; [by exists next_function|by exists next_object|
      by exists next_object|by exists next_function|by exists next_function].
  Qed.
End Graph.

Section Typing.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Variable saved : iProp Σ.
  Local Notation extra := (λ (_ : descent) (_ : option nat), saved).
  Local Notation policy := (private_roots extra).
  Local Notation action := (instruction_effect next_effective next_pool [ObjectValue 2]
    LookupAttribute [ObjectValue 6;ObjectValue 2]).

  (* The descriptor updates its counter. The persistent graph shape
     is unchanged. Acquire a fresh root before releasing the temporary
     receiver and name, including when the result is the name itself. *)
  Lemma next_support held w :
    ⊢ supports_expression γ next_heap policy held w action.
  Proof.
    iApply (supports_exact _ _ _ _ _ _ _ _ (next_read _ w)).
    iApply (acquire_temporaries γ next_heap policy [next_callable w] held w None).
    by constructor; [apply next_callable_live|constructor].
  Qed.

  Lemma next_ready key f xs w :
    next_dispatch f xs w = PythonFrame key ->
    stack_frame_ready next_effective next_bodies next_calls γ next_heap extra key f xs w.
  Proof.
    intros Hsel. apply next_dispatch_python in Hsel as (-> & -> & ->).
    exists next_instructions. split; first apply lower_next. split; first apply next_pool_live.
    apply (frame_chain _ _ _ _ _ _ _ [] [ReadLocal 0;LoadNameLiteral 0;LookupAttribute]
      [ReadLocal 0;InvokeObject 1]).
    eapply type_local with (v := ObjectValue 2); first done.
    eapply type_name with (x := 6) (key := next_key); first done.
    eapply type_known with (r := Returned (ObjectValue (next_callable w)))
      (after := after_getter w); [apply next_support|apply next_read|].
    apply TypeResult. cbn [frame_continuation].
    eapply frame_local with (v := ObjectValue 2); first done.
    apply (frame_invoke _ _ _ _ _ _ _ (next_callable w) [2] [] []).
    - intros y after Hcall. constructor. exists (Returned y). split; first done.
      by apply next_enter.
    - intros e after Hcall. exists (Raised e). split; first done. by apply next_enter.
  Qed.
End Typing.
