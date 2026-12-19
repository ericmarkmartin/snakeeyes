From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Calls VectorArguments VectorCall.
From SnakeEyes.Iris Require Import Contract Calls.
From SnakeEyes.CAPI Require Import Ternary Forward Reference ObjectCall Calls.
From SnakeEyes.CPython Require Import Thread VectorBridge BoundEntry BoundArguments BoundCallbacks.
From SnakeEyes.Examples.Calls Require Import Code.

Section Clients.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable resolve : W -> Id -> option addr.

  (* Specialize the generated public client at absent keywords and a
     resolved vector target. Its caller observes the original packed
     tuple identity in the same Iris postcondition as generic_kwargs_spec. *)
  Theorem run_client_kwargs_vector env mt dict vector api size get entry client t p a f args w :
    dispatch (calls m) w f = VectorCall -> tuple_args (calls m) w args ->
    fntbl_entry client (impl_client_kwargs entry) -∗
    bc_public env mt dict vector api size get entry -∗ thread_get runtime get t -∗
    vector_target_access m runtime receiver resolve -∗
    vector_callbacks m runtime receiver owned address resolve -∗
    (⌜tuple_args (calls m) w args⌝ -∗ bc_unpack m runtime receiver address a f args w) -∗
    receiver p f -∗ receiver a args -∗ runtime w None -∗
    run (object_binding owned
        (λ a : loc * loc * loc, call_three client a.1.1 (val_of_loc a.1.2) a.2))
      (p,a,NULL_loc) (λ out, receiver p f ∗ receiver a args ∗
        live_argument receiver NULL_loc None ∗ callback_post (calls m) runtime f (Some args) None w out)%I.
  Proof.
    iIntros (Hroute Htuple) "Hclient Hcode Hget Htarget Hcallback Hopen Hp Ha Hw".
    iPoseProof ("Hopen" with "[//]") as "Hopen".
    iApply (wp_forward_three client entry PtrOp with "Hclient");
      [apply val_of_loc_n_length | apply mem_cast_id_loc |].
    iPoseProof (wp_PyObject_Call_vector m runtime receiver owned address resolve
      env mt dict vector api size get entry t p a f args w Hroute
      with "Hcode Hget Htarget Hcallback Hopen Hp Ha Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(Hp & Ha & Hpost)".
    iEval (rewrite callback_result_equiv) in "Hpost".
    iDestruct "Hpost" as (out) "[Href Hout]". iExists out. by iFrame.
  Qed.
End Clients.
