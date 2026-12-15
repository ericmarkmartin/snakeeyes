From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Text TextTransform.
From SnakeEyes.Iris Require Import Contract Effects Reference ObjectCall Temporary.
Require SnakeEyes.Iris.TextTransform.
From SnakeEyes.CAPI Require Import Binary Indexed Ternary Reference CString Text
  Ssize Binding ObjectCall WithTemporary.

Definition split_expr (api : loc) (a : loc * loc * val) :=
  Call (Val api) [Val a.1.1; Val a.1.2; Val a.2].
Definition pair_expr api (a : loc * loc) := call_pair api a.1 a.2.
Definition replace_expr (api : loc) (a : loc * loc * loc * val) :=
  Call (Val api) [Val a.1.1.1; Val a.1.1.2; Val a.1.2; Val a.2].
Definition translate_expr api (a : loc * loc * loc) :=
  call_three api a.1.1 (val_of_loc a.1.2) a.2.

Section Transform.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : transform_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Let tm := text_ops model.

  (* NULL means whitespace splitting or, for join, the space character.
     Python None is an object and cannot stand in for either NULL. *)
  Definition split_spec dir api :=
    Iris.TextTransform.split_spec model runtime receiver (live_argument receiver)
      index_value dir (object_binding owned_ref (split_expr api)).

  Definition partition_spec dir api :=
    Iris.TextTransform.partition_spec model runtime receiver dir
      (object_binding owned_ref (pair_expr api)).

  Definition splitlines_spec api :=
    Iris.TextTransform.splitlines_spec model runtime receiver
      (λ v n, val_to_Z v i32 = Some n)
      (object_binding owned_ref (λ a : loc * val, call_index api a.1 a.2)).

  Definition replace_spec api :=
    Iris.TextTransform.replace_spec model runtime receiver index_value
      (object_binding owned_ref (replace_expr api)).

  Definition join_spec api :=
    Iris.TextTransform.join_spec model runtime receiver (live_argument receiver)
      (object_binding owned_ref (pair_expr api)).

  Definition percent_spec api :=
    Iris.TextTransform.percent_spec model runtime receiver
      (object_binding owned_ref (pair_expr api)).

  Definition translate_spec api :=
    Iris.TextTransform.translate_spec model runtime receiver optional_cstring
      (object_binding owned_ref (translate_expr api)).

  Lemma wp_percent_string_call api p q fmt arg s w :
    string_view tm w arg s -> exact_string tm w arg = true ->
    Indexed.contents (arrays model) Indexed.TuplePayload w arg = None ->
    percent_spec api -∗ text_arg tm receiver p w fmt [37;115] -∗ receiver q arg -∗ runtime w None -∗
    WP call_pair api p q {{ v, receiver p fmt ∗ receiver q arg ∗
      object_post runtime owned_ref (yields_text model s) v }}.
  Proof.
    iIntros (Hs Hx Htuple) "Hapi Hp Hq Hw".
    iPoseProof (Iris.TextTransform.run_percent_string model runtime receiver
      (object_binding owned_ref (pair_expr api)) p q fmt arg s w Hs Hx Htuple
      with "Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "[Href H]". iDestruct "H" as (after Hout) "[[$ $] Hw]".
    rewrite object_post_equiv. iExists out, after. iSplit; first done.
    rewrite -result_reference_equiv. by iFrame.
  Qed.

  Variable release : O -> option E -> W -> W -> Prop.

  Definition rejoin_result dir p q x y sep limit s w v :=
    (receiver p x ∗ live_argument receiver q (Some y) ∗
      object_post runtime owned_ref (rejoin_action model release dir y sep limit s w) v)%I.

  Lemma wp_rejoin_calls dir join split dec p q i x y s sep limit w :
    val_to_Z i ssize_t = Some limit -> string_view tm w y sep ->
    split_spec dir split -∗ join_spec join -∗ decref_spec runtime owned_ref release dec -∗
    object_loan receiver owned_ref wp_if_precond -∗
    text_arg tm receiver p w x s -∗ live_argument receiver q (Some y) -∗ runtime w None -∗
    WP Call (Val split) [Val p; Val q; Val i]
      {{ temporary_test (call_pair join q) dec (rejoin_result dir p q x y sep limit s w) }}.
  Proof.
    iIntros (Hi Hsep) "Hsplit Hjoin Hdec Hlend Hp Hq Hw".
    iEval (rewrite decref_spec_equiv) in "Hdec".
    iPoseProof (Iris.TextTransform.run_rejoin model runtime receiver (live_argument receiver)
      index_value owned_ref pointer_value wp_if_precond release dir
      (projected_binding (split_expr split) id) (projected_binding (pair_expr join) id)
      (projected_binding (λ v, Call (Val dec) [Val v]) (λ _, tt))
      p q i x y s sep limit w Hi Hsep with "Hsplit Hjoin Hdec Hlend Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iApply (test_temporary _ _ (Iris.TextTransform.rejoin_post model runtime receiver
      (live_argument receiver) owned_ref pointer_value release dir p q x y sep limit s w)
      with "H").
    iIntros (r) "($ & $ & H)". by rewrite object_post_equiv.
  Qed.
End Transform.
