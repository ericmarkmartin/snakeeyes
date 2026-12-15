From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Lookup Names BuildPlan BuildUnits BuildTrace
  VariadicCalls StackCall StackPlan.
From SnakeEyes.CAPI Require Import Reference CString BuildInput BuildPlan BuildHook
  VariadicCalls StackCall.
From SnakeEyes.Examples.StackCall Require Import Code Proof.
Local Open Scope list_scope.

Section Callbacks.
  Context `{!refinedcG Σ} {W Key Slot E : Type}.
  Variable m : StackPlan.model W Z Key Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Z -> iProp Σ.
  Variable a b c d : hook Σ W Z E.
  Local Notation callbacks := [a;b;c;d].
  Local Notation p := (BuildHook.sequence callbacks).
  Local Notation vs := (BuildHook.values callbacks).
  Local Notation live := (λ h x, live_argument receiver h (Some x)).
  Local Notation ok := (ready runtime owned).
  Definition spelling := [79;38;79;38;79;38;79;38].

  Theorem wp_miss client entry h x s key f w :
    (forall fn mid, ~read_name (StackPlan.lookup m) Attribute x key w (Returned fn) mid) ->
    fntbl_entry client (impl_client_method_steps entry) -∗
    method_api m runtime receiver owned steps entry -∗
    live h x -∗ cstring_fraction s.1 s.2 key -∗ cstring_fraction f.1 f.2 spelling -∗
    ([∗ list] k ∈ callbacks, ok k) -∗ runtime w None -∗
    WP call method_args client (h,s,f,vs) {{ v, live h x ∗
      cstring_fraction s.1 s.2 key ∗ cstring_fraction f.1 f.2 spelling ∗
      ([∗ list] k ∈ callbacks, ok k) ∗
      object_post runtime owned (read_name (StackPlan.lookup m) Attribute x key w) v }}.
  Proof.
    iIntros (Hmiss) "Hfn Hapi Hx Hs Hf Hjobs Hw".
    iPoseProof (wp_method_steps m runtime receiver owned with "Hfn Hapi") as "Hclient".
    iPoseProof (wp_known m runtime receiver owned method_args named_input steps client
      h s f vs x (Some key) p w false (read_name (StackPlan.lookup m) Attribute x key)
      with "Hclient Hx [Hs] [Hf] [Hjobs] Hw") as "H".
    - done.
    - do 8 (constructor; first done). constructor.
    - intros u out final. by apply (missing (variadic m) (replace_error (units m)) (memory m)
        x key _ u w out final Hmiss).
    - iExists key. by iFrame.
    - iSplit; first done. iExact "Hf".
    - by rewrite inputs.
    - iApply (wp_wand with "H"). iIntros (v) "($ & Hs & [_ $] & Hb & $)".
      iDestruct "Hs" as (name [= <-]) "$". by rewrite /back /StackReserve.resources /Iris.BuildCall.conditional inputs.
  Qed.

  Variable log : W -> list Z.
  Local Notation core := (BuildUnits.objects (units m)).
  Local Notation replace := (replace_error (units m)).
  Local Notation drop := (λ (x : Z) (_ : E), [-x]).
  Local Notation quiet := (λ _ _ : E, @nil Z).
  Local Notation predict := (forecast drop quiet (@rev Z) []).
  Local Notation bodies := [body a;body b;body c;body d].
  Variable watch : cleanup_observer log drop quiet core replace.

  (* On a stack, [1,2] retires in order after processing the unused
     fourth unit. The corresponding tuple would retire 2 before 1. *)
  Lemma third_fails (e : E) :
    predict [(Returned 1,[1]);(Returned 2,[2]);(Raised e,[3]);(Returned 4,[4])] =
      Some (e,[1;2;3;4;-4;-1;-2]).
  Proof. done. Qed.

  Lemma secondary (e other : E) :
    predict [(Returned 1,[1]);(Returned 2,[2]);(Raised e,[3]);(Raised other,[4])] =
      Some (e,[1;2;3;4;-1;-2]).
  Proof. done. Qed.

  Theorem wp_failed client entry h target f w ts e events :
    Forall2 (records log) bodies ts -> predict ts = Some (e,events) ->
    fntbl_entry client (impl_client_steps entry) -∗
    function_api m runtime receiver owned steps entry -∗
    live h target -∗ cstring_fraction f.1 f.2 spelling -∗
    ([∗ list] k ∈ callbacks, ok k) -∗ runtime w None -∗
    WP call function_args client (h,tt,f,vs) {{ v, live h target ∗ cstring_fraction f.1 f.2 spelling ∗
      ([∗ list] k ∈ callbacks, BuildHook.back k) ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      ∃ final, ⌜log final = log w ++ events⌝ ∗ runtime final (Some e) }}.
  Proof.
    iIntros (Hobs Hpred) "Hfn Hapi Hx Hf Hjobs Hw".
    iPoseProof (wp_steps m runtime receiver owned with "Hfn Hapi") as "Hclient".
    iPoseProof (wp_call m runtime receiver owned function_args unnamed steps client
      h tt f vs target None p w with "Hclient Hx [] [Hf] [Hjobs] Hw") as "H".
    - done.
    - do 8 (constructor; first done). constructor.
    - done.
    - iSplit; first done. iExact "Hf".
    - by rewrite inputs.
    - iApply (wp_wand with "H"). iIntros (v) "($ & _ & [_ $] & H)".
      iDestruct "H" as (u) "[Hb H]". iDestruct "H" as (out final Hcall) "Hr".
      apply local_call in Hcall as [-> Hrun]; last by repeat constructor.
      destruct (predict_stack log drop quiet core replace watch (apply_stack (variadic m) target)
        bodies ts e events Hobs Hpred w out final Hrun) as [-> Hlog].
      iEval (rewrite /back /StackReserve.resources /Iris.BuildCall.conditional outputs) in "Hb".
      iDestruct "Hr" as "[Hv Hw]". by iFrame.
  Qed.
End Callbacks.
