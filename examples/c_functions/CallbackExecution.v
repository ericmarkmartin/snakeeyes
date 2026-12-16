From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples CallStack Participants
  CallExecution.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativePair NativeReturn.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackRuns.

(* Exact footprint of one completed two-pointer frame, including
   Caesium's provenance records for the two now-dead stack slots. *)
Definition frame_change fn self obj σ τ :=
  ∃ a b hs, pair_storage fn self obj σ a b hs ∧
    released (pair_frame fn a b) (entry_state σ hs) τ.

Lemma frame_restores fn self obj σ τ :
  pair_layout fn -> frame_change fn self obj σ τ ->
  τ.(st_heap).(hs_heap) = σ.(st_heap).(hs_heap) ∧ τ.(st_fntbl) = σ.(st_fntbl).
Proof.
  intros Hlayout (a & b & hs & Hslots & Hfree & Htable). split; last done.
  destruct (release_pair _ _ _ _ _ _ _ Hlayout Hslots) as (t & [Ht _] & Hheap).
  by rewrite (free_blocks_inj _ _ _ _ _ Hfree Ht).
Qed.

Section Execution.
  Context {W Id Frame A B : Type}.
  Variable choose : Id -> list Id -> W * state -> destination Frame callback.
  Variable python : participant (W * state) Id Id Frame A B.
  Variable ptr : pointers Id.
  Variable syms : symbols.
  Variable retain : Id -> W -> W.
  Variable fallback : positional W Id Id.
  Local Notation native := (methods ptr syms retain fallback).
  Local Notation p := (mixed choose python native).
  Local Notation m := (stack_semantics p).
  Local Notation code k := (method_body syms k).
  Local Notation frame k x := (frame_change (code k) NULL_loc (address_of ptr x)).

  Theorem execute_echo f x w σ out u τ :
    linked syms σ ->
    enter m (NativeEntry Echo) f [x] (w,σ) out (u,τ) <->
      out = Returned x ∧ u = retain x w ∧ frame Echo x σ τ.
  Proof.
    intros H. rewrite (run_method choose python ptr syms retain fallback _ _ _ _ _ _ _ H).
    destruct H as [_ [Haddr _]]. split.
    - intros (a & b & hs & Hslots & Hrun).
      apply (run_echo_body choose python ptr syms retain fallback x σ a b hs w out u τ
        Haddr Hslots) in Hrun as [-> [-> Hfree]]. repeat split; by exists a,b,hs.
    - intros [-> [-> (a & b & hs & Hslots & Hfree)]].
      exists a,b,hs. split; first done.
      by apply (run_echo_body choose python ptr syms retain fallback x σ a b hs _ _ _ _
        Haddr Hslots).
  Qed.

  (* The callee may itself call C, allocate, raise, or change the
     abstract world. The result and indicator are passed through.
     Exactly the suspended frame must be releasable on return. *)
  Theorem execute_relay_at f x w σ out u τ :
    σ.(st_fntbl) !! relay_at syms = Some (code Relay) ->
    σ.(st_fntbl) !! invoke_at syms = None ->
    enter m (NativeEntry Relay) f [x] (w,σ) out (u,τ) <->
      ∃ a b hs mid, pair_storage (code Relay) NULL_loc (address_of ptr x) σ a b hs ∧
        call m x [] (w,entry_state σ hs) out (u,mid) ∧
        released (pair_frame (code Relay) a b) mid τ.
  Proof.
    intros H Haddr. rewrite (run_method_at choose python ptr syms retain fallback Relay
      f x σ w out (u,τ) H). split.
    - intros (a & b & hs & Hslots & Hrun).
      apply (run_relay_body choose python ptr syms retain fallback x σ a b hs w out u τ
        Haddr Hslots) in Hrun as (mid & Hcall & Hfree). by exists a,b,hs,mid.
    - intros (a & b & hs & mid & Hslots & Hcall & Hfree).
      exists a,b,hs. split; first done.
      apply (run_relay_body choose python ptr syms retain fallback x σ a b hs _ _ _ _
        Haddr Hslots). by exists mid.
  Qed.

  Theorem execute_relay f x w σ out u τ :
    linked syms σ ->
    enter m (NativeEntry Relay) f [x] (w,σ) out (u,τ) <->
      ∃ a b hs mid, pair_storage (code Relay) NULL_loc (address_of ptr x) σ a b hs ∧
        call m x [] (w,entry_state σ hs) out (u,mid) ∧
        released (pair_frame (code Relay) a b) mid τ.
  Proof. intros [Hfn [_ Haddr]]. apply execute_relay_at; [apply (Hfn Relay)|done]. Qed.

  (* A common special case is a Python frame whose operations do
     not modify the C heap. Its abstract effects can still be arbitrary. *)
  Theorem relay_preserving f x w σ out u τ (action : effect W Id Id) :
    linked syms σ ->
    (∀ s r v t, call m x [] (w,s) r (v,t) <-> action w r v ∧ t = s) ->
    enter m (NativeEntry Relay) f [x] (w,σ) out (u,τ) <->
      action w out u ∧ frame Relay x σ τ.
  Proof.
    intros H Hcall. rewrite (execute_relay f x w σ out u τ H). split.
    - intros (a & b & hs & mid & Hslots & Hrun & Hfree).
      apply Hcall in Hrun as [Hrun ->]. split; first done. by exists a,b,hs.
    - intros [Hrun (a & b & hs & Hslots & Hfree)].
      exists a,b,hs,(entry_state σ hs). split; first done. split; last done. by apply Hcall.
  Qed.
End Execution.
