From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart.
From SnakeEyes.Examples.CFunctions Require Import NullaryForward HandledClient.

(* The resolver only needs the reachable instructions. An entire
   Caesium function can include uninspected syntax and annotations.
   Test the nullary forwarding shape as a registration condition. *)
Definition nullary_target (fn : function) : option val :=
  match fn.(f_args), fn.(f_local_vars) with
  | [], [] =>
      match (entered_frame fn []).(rf_fn).(f_code) !! fn.(f_init) with
      | Some (Return (Call (Val target) [])) => Some target
      | _ => None
      end
  | _, _ => None
  end.

Lemma nullary_target_ok fn api :
  nullary_target fn = Some (val_of_loc (fn_loc api)) <-> forwards_nullary fn api.
Proof.
  unfold nullary_target, forwards_nullary. split.
  - repeat case_match; naive_solver.
  - by intros (-> & -> & ->).
Qed.

Definition registered_reader (client api : addr) (σ : state) : bool :=
  match σ.(st_fntbl) !! client, σ.(st_fntbl) !! api with
  | Some fn, None => bool_decide (nullary_target fn = Some (val_of_loc (fn_loc api)))
  | _, _ => false
  end.

Lemma registered_shape client api σ :
  registered_reader client api σ = true <->
  ∃ fn, σ.(st_fntbl) !! client = Some fn ∧ forwards_nullary fn api ∧ σ.(st_fntbl) !! api = None.
Proof.
  unfold registered_reader. repeat case_match; try naive_solver.
  rewrite bool_decide_eq_true nullary_target_ok. naive_solver.
Qed.

Lemma handled_registered client api σ :
  handled_link client api σ -> registered_reader client api σ = true.
Proof.
  intros [Hclient Hapi]. apply registered_shape. eexists. split; first done.
  split; [apply handled_forwards|done].
Qed.
