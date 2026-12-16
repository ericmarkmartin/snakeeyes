From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import StatementSlots StatementAssign.
From SnakeEyes.CAPI Require Import NativeHistory.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge ManagerBounds StatementHistory.

(* The next job sees the post-evaluation slots. Only that job runs
   after a successful assignment, with no additional stack capacity
   charged for moving a root between local slots. *)
Section Assignment.
  Context {W Id A E : Type}.
  Local Notation stateful := (W * state)%type.
  Local Notation output := (local_result Id A E).
  Variable syms : symbols.
  Variable place : LocalStore.site.
  Variable rhs : list Id -> effect stateful Id E.
  Variable next : local_effect stateful Id A E.
  Variable xs : list Id.
  Local Notation action := (assign_effect place rhs next xs).

  Lemma history_failed_store w n e t :
    history syms (rhs xs) w n (Raised e) t ->
    history syms action w n (xs,Raised e) t.
  Proof.
    intros H σ Hlink. destruct (H _ Hlink) as [Hall Hwitness]. split.
    - intros r u τ (ans & [mid μ] & Hrun & Hrest).
      apply Hall in Hrun as [-> [-> Hp]]. by destruct Hrest as [-> [= -> ->]].
    - intros Hroom. destruct (Hwitness Hroom) as (τ & Hrun & Hp).
      exists τ. split; last done. by exists (Raised e),(t,τ).
  Qed.

  Lemma history_store w n v u k current t :
    history syms (rhs xs) w n (Returned v) u ->
    history syms (next (LocalStore.values place v xs)) u k current t ->
    history syms action w (Nat.max n k) (LocalStore.leave place current) t.
  Proof.
    intros Hrhs Hnext.
    pose (continue := λ r : api_result Id E, match r with
      | Returned x => λ m result z,
          ∃ out, next (LocalStore.values place x xs) m out z ∧ result = LocalStore.leave place out
      | Raised e => λ m (result : output) z, result = (xs,Raised e) ∧ z = m
      end).
    apply (history_redirect _ _ (then_history (rhs xs) continue) _ w).
    - intros σ result z. split; intros (a & m & H & Hr);
        exists a,m; split; first done; by destruct a.
    - apply (history_compose _ _ _ _ _ _ _ _ _ _ Hrhs).
      exact (history_map syms _ (LocalStore.leave place) (continue (Returned v))
        u u _ _ _ (λ _ _ _,iff_refl _) Hnext).
  Qed.
End Assignment.
