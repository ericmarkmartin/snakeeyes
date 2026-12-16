From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects ContextManager.
From SnakeEyes.Palladium Require Import StatementSlots WithTail.
From SnakeEyes.CAPI Require Import NativeHistory.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge ManagerBounds StatementHistory.

Local Open Scope nat_scope.

(* Each phase may run generated code. The next phase starts from
   the resulting private state, with the linkage and available
   capacity preserved even if a temporary address was allocated. *)
Section Scope.
  Context {W Slot E : Type} `{Countable Id}.
  Local Notation V := (W * state)%type.
  Variable syms : symbols.
  Variable model : context_model V Id Slot E.

  Definition entry_reply_history (saved : Id) (reply : api_result Id E) v
      (out : api_result (Id * Id) E) t :=
    match reply with
    | Returned x => out = Returned (saved,x) ∧ t = v
    | Raised e => out = Raised e ∧ drop_temporary model saved (Some e) v t
    end.

  Definition entry_after_capture (setup : api_result (Id * Id) E) v
      (out : api_result (Id * Id) E) t :=
    match setup with
    | Returned (enter,saved) =>
        then_history (invoke_enter model enter) (entry_reply_history saved) v out t
    | Raised e => out = Raised e ∧ t = v
    end.

  Lemma history_enter manager w n setup ready k out t :
    history syms (capture model manager) w n setup ready ->
    history syms (entry_after_capture setup) ready k out t ->
    history syms (enter_context model manager) w (Nat.max n k) out t.
  Proof.
    intros Hcap Hafter.
    apply (history_redirect _ _ (then_history (capture model manager) entry_after_capture) _ w).
    - intros σ reply u. split.
      + intros [e v Hfail | f g first e v last Hcall Hrun Hdrop | f g first x last Hcall Hrun].
        * by exists (Raised e),v.
        * exists (Returned (f,g)),first. split; first done. by exists (Raised e),v.
        * exists (Returned (f,g)),first. split; first done. by exists (Returned x),last.
      + intros ([[f g]|e] & v & Hcap' & Htail).
        * destruct Htail as ([x|e] & after & Hrun & [-> Hlast]).
          -- subst u. by eapply Entered.
          -- by eapply EnterFailed.
        * destruct Htail as [-> ->]. by apply CaptureFailed.
    - exact (history_compose _ _ _ _ _ _ _ _ _ _ Hcap Hafter).
  Qed.

  Corollary history_entry_success manager w n f g ready k x t :
    history syms (capture model manager) w n (Returned (f,g)) ready ->
    history syms (invoke_enter model f) ready k (Returned x) t ->
    history syms (enter_context model manager) w (Nat.max n k) (Returned (g,x)) t.
  Proof.
    intros Hcap Hrun. apply (history_enter _ _ _ _ _ _ _ _ Hcap).
    rewrite -(Nat.max_0_r k).
    apply (history_compose syms _ (entry_reply_history g) _ _ _ _ _ _ _ Hrun).
    by apply history_local.
  Qed.

  Context {A : Type}.
  Variable body next : local_effect V Id A E.
  Variable old : option nat.
  Variable header : effect V Id E.
  Variable xs : list Id.
  Local Notation opening := (chain header (enter_context model)).

  Definition on_open (setup : api_result (Id * Id) E) v (out : local_result Id A E) t :=
    match setup with
    | Returned (saved,x) => run_bound model body next old saved (x::xs) v out t
    | Raised e => out = (xs,Raised e) ∧ t = v
    end.

  Lemma history_scope w l setup u r answer t :
    history syms opening w l setup u ->
    history syms (on_open setup) u r answer t ->
    history syms (scoped_statement model body next old header xs) w (Nat.max l r) answer t.
  Proof.
    exact (history_compose syms opening on_open w l setup u r answer t).
  Qed.

  Corollary history_scope_success w l saved x u n ys reason mid k result ready m current after :
    history syms opening w l (Returned (saved,x)) u ->
    history syms (body (x::xs)) u n (ys,reason) mid ->
    history syms (leave_context model saved reason) mid k result ready ->
    history syms (after_leave next ys result) ready m current after ->
    history syms (scoped_statement model body next old header xs)
      w (Nat.max l (Nat.max n (Nat.max k m))) (close_slots old current) after.
  Proof.
    intros Hsetup Hb Hl Htail.
    apply (history_scope _ _ _ _ _ _ _ Hsetup).
    pose (cleanup := λ r : local_result Id A E,
      then_history (leave_context model saved r.2) (after_leave next r.1)).
    apply (history_map syms (then_history (body (x::xs)) cleanup) (close_slots old) _ _ u).
    - intros σ out t. split.
      + intros (zs & r & z & answer & t' & last & Hbody & Hexit & Hnext & ->).
        exists last. split; last done. exists (zs,r),z. split; first done. by exists answer,t'.
      + intros (last & ([zs r] & z & Hbody & answer & t' & Hexit & Hnext) & ->).
        by exists zs,r,z,answer,t',last.
    - apply (history_compose _ _ _ _ _ _ _ _ _ _ Hb).
      exact (history_compose _ _ _ _ _ _ _ _ _ _ Hl Htail).
  Qed.
End Scope.
