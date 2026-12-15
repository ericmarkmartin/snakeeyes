From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text BuildPlan BuildUnits VariadicCalls StackCall StackPlan.
From SnakeEyes.Iris Require Import Contract Effects StackReserve StackCall.
From SnakeEyes.CAPI Require Import Forward Reference ObjectCall Vararg BuildValue BuildInput
  BuildCall BuildPlan BuildLink VariadicCalls.
Local Open Scope list_scope.

Definition call {S : Type} (prefix : loc -> S -> list val)
    (api : loc) (a : loc * S * format_arg * list val) :=
  Call (Val api) (Val <$> (prefix a.1.1.1 a.1.1.2 ++ val_of_loc a.1.2.1 :: a.2)).
Definition function_args (h : loc) (_ : unit) := [val_of_loc h].
Definition method_args (h : loc) (s : format_arg) := [val_of_loc h;val_of_loc s.1].

Section Calls.
  Context {W Key Slot E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : StackPlan.model W Id Key Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Local Notation a := (input Σ W Id E).
  Local Notation action := (BuildLink.action (units m)).
  Local Notation queue := (StackPlan.jobs m action).
  Local Notation vm := (variadic m).
  Local Notation replace := (replace_error (units m)).
  Local Notation pre := (before runtime receiver owned).
  Local Notation post := (after receiver).
  Local Notation live := (BuildValue.live receiver).

  Definition api {S} (prefix : loc -> S -> list val) (name : S -> option text -> iProp Σ)
      kinds entry :=
    StackCall.spec vm replace (memory m) runtime live name fmt (BuildCall.physical args kinds)
      pre post queue (object_binding owned (call prefix entry)).

  Definition function_api := api function_args unnamed.
  Definition method_api := api method_args named_input.

  Definition back (p : plan a) used := resources (pre p) (post p) used.
  Definition operation x key (p : plan a) := StackPlan.invoke m action x key p.

  Context {S : Type}.
  Variable prefix : loc -> S -> list val.
  Variable name : S -> option text -> iProp Σ.
  Variable kinds : list kind.

  Theorem wp_forward_call head format names client entry :
    length names = length kinds ->
    (forall h s, Forall2 well_typed (prefix h s) head) ->
    forwards (head ++ params format names kinds) entry ->
    fntbl_entry client (forwarder (head ++ params format names kinds) entry) -∗
    api prefix name kinds entry -∗ api prefix name kinds client.
  Proof.
    iIntros (Hlen Hhead Hfwd) "#Hfn #Hapi !>". iIntros (h s f vs x key p w) "Hx Hs Hf %Hv Hp Hw".
    iApply (wp_forward (head ++ params format names kinds) client entry
      (prefix h s ++ val_of_loc f.1 :: vs) with "Hfn"); first done.
    - apply Forall2_app; first done. constructor; first apply pointer_arg.
      destruct Hv as [Hshape Htypes]. by eapply all_typed; eauto.
    - by iApply ("Hapi" $! h s f vs x key p w with "Hx Hs Hf [//] Hp Hw").
  Qed.

  Theorem wp_call entry h s f vs x key p w :
    shape p = kinds -> Forall2 denotes vs (args p) ->
    api prefix name kinds entry -∗ live h x -∗ name s key -∗ fmt f p -∗ pre p -∗ runtime w None -∗
    WP call prefix entry (h,s,f,vs) {{ v, live h x ∗ name s key ∗ fmt f p ∗
      ∃ used, back p used ∗ object_post runtime owned (operation x key p used w) v }}.
  Proof.
    iIntros (Hshape Hvs) "#Hapi Hx Hs Hf Hp Hw".
    iPoseProof ("Hapi" $! h s f vs x key p w with "Hx Hs Hf [] Hp Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "[Hr H]". iDestruct "H" as (used final Hcall) "(Hx & Hs & Hf & _ & Hb & Hw)".
    iFrame "Hx Hs Hf". iExists used. iFrame "Hb". iExists out,final. iSplit; first done.
    by destruct out; iFrame.
  Qed.

  Theorem wp_known entry h s f vs x key p w used (op : effect W Id E) :
    shape p = kinds -> Forall2 denotes vs (args p) ->
    (forall u out final, operation x key p u w out final -> u = used /\ op w out final) ->
    api prefix name kinds entry -∗ live h x -∗ name s key -∗ fmt f p -∗ pre p -∗ runtime w None -∗
    WP call prefix entry (h,s,f,vs) {{ v, live h x ∗ name s key ∗ fmt f p ∗
      back p used ∗ object_post runtime owned (op w) v }}.
  Proof.
    iIntros (Hshape Hv Hknown) "Hapi Hx Hs Hf Hp Hw".
    iPoseProof (wp_call entry h s f vs x key p w Hshape Hv
      with "Hapi Hx Hs Hf Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & H)".
    iDestruct "H" as (u) "[Hb H]". iDestruct "H" as (out final Hrun) "Hr".
    destruct (Hknown _ _ _ Hrun) as [-> Hdone]. iFrame "Hb". iExists out,final. by iFrame.
  Qed.
End Calls.
