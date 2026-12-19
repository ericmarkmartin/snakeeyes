From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Calls VectorArguments VectorCall.
From SnakeEyes.Iris Require Import Contract Calls.
From SnakeEyes.CAPI Require Import Ternary Forward Reference ObjectCall Calls.
From SnakeEyes.CPython Require Import Thread VectorFields VectorBridge BoundVector BoundArguments
  BoundCallbacks PackedCallFrame PackedCall PackedBindings.
From SnakeEyes.Examples.VectorCall Require Import Code.

Local Open Scope string_scope.

Section Clients.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable resolve : W -> Id -> option addr.

  (* Specialize the generated public client at absent keywords and a
     resolved vector target. Its caller observes the original packed
     tuple identity in the same Iris postcondition as packed_spec. *)
  Theorem run_client_packed_vector env e mt dict size entry client t p a f args w :
    dispatch (calls m) w f = VectorCall -> tuple_args (calls m) w args ->
    fntbl_entry client (impl_client_packed entry) -∗
    pk_entries env e entry -∗ bc_vector_entries mt dict (pk_invoke e) size -∗
    thread_get runtime (vc_get env) t -∗
    vector_target_access m runtime receiver resolve -∗
    vector_callbacks m runtime receiver owned address resolve -∗
    (⌜tuple_args (calls m) w args⌝ -∗ bc_unpack m runtime receiver address a f args w) -∗
    receiver p f -∗ receiver a args -∗ runtime w None -∗
    run (object_binding owned
        (λ a : loc * loc * loc, call_three client a.1.1 (val_of_loc a.1.2) a.2))
      (p,a,NULL_loc) (λ out, receiver p f ∗ receiver a args ∗
        live_argument receiver NULL_loc None ∗ callback_post (calls m) runtime f (Some args) None w out)%I.
  Proof.
    iIntros (Hroute Htuple) "Hclient Hapi Hcode Hget Htarget Hcallback Hopen Hp Ha Hw".
    iPoseProof ("Hopen" with "[//]") as "Hopen".
    iApply (wp_forward [("receiver", PtrOp); ("args", PtrOp); ("keywords", PtrOp)]
      client entry [val_of_loc p;val_of_loc a;val_of_loc NULL_loc] with "Hclient");
      [check_forwarder|check_arguments|].
    iPoseProof (wp_PyVectorcall_Call_vector m runtime receiver owned address resolve
      env e mt dict entry size t p a f args w Hroute
      with "Hapi Hcode Hget Htarget Hcallback Hopen Hp Ha Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(Hp & Ha & Hpost)".
    iEval (rewrite callback_result_equiv) in "Hpost".
    iDestruct "Hpost" as (out) "[Href Hout]". iExists out. by iFrame.
  Qed.
End Clients.
