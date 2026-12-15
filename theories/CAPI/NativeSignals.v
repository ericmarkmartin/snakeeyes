From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import NativeSignals.
From SnakeEyes.Iris Require Import Contract NativeSignals.
From SnakeEyes.CAPI Require Import Binding.

(* On the Linux ABI SIG_DFL is null. SIG_IGN and SIG_ERR are
   distinguished pointer tokens. No call through either is justified. *)
Record handler_encoding (H : Type) := HandlerEncoding {
  handler_address : option (native_handler H) -> loc;
  signal_default : handler_address (Some DefaultAction) = NULL_loc;
  handler_injective : Inj (=) (=) handler_address
}.
Arguments handler_address {H} _ _.
Arguments signal_default {H} _.
Arguments handler_injective {H} _.

Section Handlers.
  Context {H : Type} `{!refinedcG Σ}.
  Variable encoding : handler_encoding H.
  Variable can_set : Z -> native_handler H -> bool -> Prop.
  Variable slot : Z -> Qp -> option (signal_action H) -> iProp Σ.
  Variable code : Z -> H -> iProp Σ.

  Definition number_arg v n := val_to_Z v i32 = Some n.
  Definition handler_result v out := val_to_loc v = Some (handler_address encoding out).

  Lemma handler_unique v out out' :
    handler_result v out -> handler_result v out' -> out = out'.
  Proof. unfold handler_result. intros H1 H2. apply (handler_injective encoding). congruence. Qed.

  Lemma null_is_default v out :
    val_to_loc v = Some NULL_loc -> handler_result v out -> out = Some DefaultAction.
  Proof.
    intros Hv Hout. eapply handler_unique; first done.
    by rewrite /handler_result (signal_default encoding).
  Qed.

  Definition call_getsig (api : loc) (v : val) := Call (Val api) [Val v].
  Definition call_setsig (api : loc) (v : val) h :=
    Call (Val api) [Val v; Val (handler_address encoding (Some h))].

  Definition getsig_api api := getsig_spec slot number_arg handler_result
    (projected_binding (call_getsig api) id).
  Definition setsig_api api := setsig_spec can_set slot code number_arg handler_result
    (projected_binding (λ arg, call_setsig api arg.1 arg.2) id).

  Lemma wp_set_read_calls set get v n old h :
    number_arg v n ->
    setsig_api set -∗ getsig_api get -∗ handler_safe code n h -∗ slot n 1 old -∗
    WP call_setsig set v h {{ _, WP call_getsig get v {{
      set_read_post can_set slot handler_result n old h }} }}.
  Proof.
    exact (set_read_calls can_set slot code number_arg handler_result
      (projected_binding (λ arg, call_setsig set arg.1 arg.2) id)
      (projected_binding (call_getsig get) id) v n old h).
  Qed.

  Lemma failed_result n old h next out v :
    replace_handler can_set n old h out next ->
    handler_result v out -> handler_result v None -> next = old.
  Proof.
    intros Hstep Hout Hfailed. have Heq := handler_unique _ _ _ Hout Hfailed.
    subst out. by eapply failed_install.
  Qed.
End Handlers.
