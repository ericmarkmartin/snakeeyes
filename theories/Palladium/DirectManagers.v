From stdpp Require Import list countable.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack Attributes
  ContextManager Interop CallStack.
From SnakeEyes.Palladium Require Import Expression ManagerStack ManagerAssets ManagerSimple.

(* Look up a method directly on the receiver's class. There are
   no inherited methods or descriptor hooks in this profile. The
   default verdict declines suppression, which also suffices for
   statements that never invoke a manager. *)
Section Profile.
  Context {W : Type} `{Countable Id}.
  Variable heap : W -> object_heap Id.
  Variable none missing : Id.
  Variable kind : W -> Id -> Id.

  Definition direct_attributes : attribute_model W Id unit Id := {|
    graph := heap;
    ancestors := λ _ _,[];
    descriptor := λ _ _,DescriptorSlots None None;
    plain_name := λ _ _ _,None;
    invoke_get := λ _ _ _,impossible_effect;
    invoke_set := λ _ _ _ _,impossible_effect;
    no_field := λ _ _ _ _ _,False;
    change_field := λ _ _ _ _ _ _,False;
    drop_replaced := λ _ _ _,False;
    general_read := λ _ _ _ _ _,False;
    general_write := λ _ _ _ _ _ _,False
  |}.

  Definition declining_managers :=
    ManagerServices direct_attributes (λ _ _ _,missing) none kind (λ _ _,None)
      (λ _ _,succeed false).

  Lemma declining_verdict : verdict_ready declining_managers heap.
  Proof.
    intros e obj w _. split; first by exists (Returned false),w.
    by intros r t [-> ->].
  Qed.

  Context {Frame Native C K : Type}.
  Variable p : handler_stack Id -> procedures W Id Id Frame Native C K.

  Lemma direct_exit_inputs s :
    (∀ w, live (heap w) none) ->
    (∀ w e, live (heap w) e -> live (heap w) (kind w e)) ->
    exit_inputs_ready heap (stack_context p s declining_managers) none.
  Proof.
    intros Hnone Hkind w [a|e] Hlive.
    - change (Forall (live (heap w)) [none;none;none]). by repeat (constructor; first apply Hnone).
    - change (Forall (live (heap w)) [kind w e;e;none]). constructor; first by apply Hkind.
      constructor; first done. constructor; [apply Hnone|done].
  Qed.
End Profile.
