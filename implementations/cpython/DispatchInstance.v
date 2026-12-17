From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result CallStack.
From SnakeEyes.Palladium Require Import StackWP NestedCalls.
From SnakeEyes.CAPI Require Import NativeMachine NativeSegment NativeStackStorage.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedPrograms.
From SnakeEyes.CPython Require Import ReferenceCounts EchoAdequacy EchoInstance EchoPath
  NoArgsSteps NestedBinding NestedAgreement NestedInstance WrappedInstance StackAgreement
  VectorServices DispatchLink DispatchRelayWP DispatchBinding DispatchSafety.

Local Open Scope Z_scope.

Definition dispatch_sites := VectorSites sites_here 192 208 224 240.
Definition routed_start :=
  {| st_heap := wrapped_start.(st_heap);
     st_fntbl := <[176 := dispatch_body dispatch_sites]> wrapped_start.(st_fntbl) |}.

(* Slot availability may vary between calls. Direct callbacks use
   the same imported entry and pass the callable as their first argument. *)
Definition routes := (unit * list nat -> nat -> bool)%type.
Definition slot_choice (direct : routes) : slot_policy :=
  λ w x, if direct w x then Some 256 else None.

Lemma routed_link direct :
  dispatch_installation handles symbols_here dispatch_sites (slot_choice direct)
    routed_start 1 nested_tail.
Proof.
  destruct wrapped_link as [Hrelay Hwrapper _ Ha Hv Hl Hsize]. constructor.
  - unfold full_link, dispatch_link, routed_start, wrapped_start, dispatch_sites, sites_here,
      echo_table. cbn [st_fntbl symbols_here relay_at invoke_at public_sites vector_at
        get_at lookup_at mask_at check_at fallback_at].
    repeat split; try by simplify_map_eq.
    all: unfold slot_choice in *; repeat case_match; simplify_eq; by simplify_map_eq.
  - exists 128,144. unfold echo_link, routed_start, wrapped_start, echo_table.
    cbn [st_fntbl symbols_here echo_at increment_at]. by simplify_map_eq.
  - exact Ha.
  - exact Hv.
  - exact Hl.
  - exact Hsize.
Qed.

Lemma routed_leaf :
  advances (to_rtexpr echo_expr) routed_start (of_val (val_of_loc (handle 11)))
    (leaf_end routed_start).
Proof. apply checked_leaf. vm_compute. split; [|split]; reflexivity. Qed.

Local Open Scope nat_scope.

Definition routed_program depth fails direct :=
  dispatched_program depth fails handles symbols_here dispatch_sites (slot_choice direct).

Theorem routed_safe depth fails direct log :
  adequate (Λ:=stack_language (routed_program depth fails direct)) NotStuck
    (Dispatching 13 [10;thunk_id depth] []) (((tt,log),routed_start),None)
    (observation depth fails handles 1 nested_tail log).
Proof.
  unfold routed_program, observation. destruct fails.
  - apply dispatch_error; first apply routed_link. split; first done. by left.
  - apply dispatch_success; first apply routed_link. split; first done. by left.
Qed.
