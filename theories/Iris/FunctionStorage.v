From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects ObjectTable MethodDef CFunctions FunctionStorage.
From SnakeEyes.Iris Require Import Ownership RootList ArgumentList ObjectTable.

Section Functions.
  Context {Fn E : Type} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (builtin Id Fn)}.
  Local Notation W := (function_world Id Fn).
  Variable class_of : builtin Id Fn -> Id.
  Variable no_memory : W -> E -> W -> Prop.
  Variable invalid : method_def Fn -> invalid_method -> W -> E -> W -> Prop.
  Variable wrong : Id -> W -> E -> W -> Prop.
  Local Notation m := (implementation class_of no_memory invalid wrong).
  Local Notation record := (describe class_of).
  Local Notation store := (table_store record).
  Local Notation fact := (table_fact record).

  Lemma create_function γ η w roots f d self module cls c loans :
    let b := Builtin d self module cls in
    check_method d cls = Accepted c -> covers loans (references b) ->
    table_heap w !! f = None -> is_class (table_heap w) (class_of b) ->
    store γ η w roots -∗ list_roots γ loans ==∗
    ∃ after, ⌜create m d self module cls w (Returned f) after⌝ ∗
      store γ η after (roots ⊎ {[+ f +]}) ∗ fact γ η f 1 b ∗ root γ f ∗ list_roots γ loans.
  Proof.
    iIntros (b Hok Hcover Hfresh Hclass) "Hs Hloans".
    iAssert ⌜record_valid (table_heap w) (record b)⌝%I as %Hvalid.
    { iDestruct "Hs" as "(_ & Hs & _)".
      iDestruct (list_roots_live with "Hs Hloans") as %Hlive.
      iPureIntro. apply function_valid; first done. apply Forall_forall.
      intros y Hy. by apply (proj1 (Forall_forall _ _) Hlive), Hcover. }
    iMod (allocate_row record γ η w roots f b Hfresh Hvalid with "Hs") as "(Hs & Hb & Hr)".
    iModIntro. iExists _. iFrame. iPureIntro. rewrite /create Hok /=.
    split; [done|by rewrite lookup_insert_eq].
  Qed.

  Lemma observed γ η w roots f q b :
    store γ η w roots -∗ fact γ η f q b -∗
    ⌜inspect m w f = Some b ∧
      get m flags f w (Returned (flags b)) w ∧
      get m callback_code f w (Returned (callback_code b)) w ∧
      get m exposed_self f w (Returned (exposed_self b)) w⌝.
  Proof.
    iIntros "Hs Hb". iDestruct (table_lookup with "Hs Hb") as %[Hrow _].
    iPureIntro. by rewrite /get /= Hrow.
  Qed.

  Lemma retain_self γ η w roots f q b x :
    exposed_self b = Some x ->
    store γ η w roots -∗ fact γ η f q b ==∗
    store γ η w (roots ⊎ {[+ x +]}) ∗ fact γ η f q b ∗ root γ x.
  Proof.
    iIntros (Hself) "Hs Hb". iApply (root_edge with "Hs Hb").
    right; right; left. by apply exposed_stored.
  Qed.
End Functions.
