From Stdlib Require Import List.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Mutation.
From SnakeEyes.Iris Require Import Contract Effects Keyed CollectionCall.
Import ListNotations.

Section Mutation.
  Context {Σ : gFunctors} {W O E H : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.

  Variable writes : write_model W O E.

  Definition set_spec kind :=
    assign_spec runtime receiver receiver (write_allowed writes kind)
      (λ x k y, write_call writes kind x k (Some y)).
  Definition delete_spec kind :=
    keyed_spec runtime receiver receiver (write_allowed writes kind)
      (λ x k, write_call writes kind x k None).

  Variable arrays : array_model W O E.
  Variable sort_effect : O -> W -> api_result unit E -> W -> Prop.

  Definition append_spec (entry : binding Σ (H * H) (api_result unit E)) : iProp Σ :=
    (□ ∀ p q x y items w, ⌜contents arrays ListPayload w x = Some items⌝ -∗
      receiver p x -∗ receiver q y -∗ runtime w None -∗
      run_effect runtime entry (p,q) (λ before, append_call arrays x items before y) w
        (λ _ _, receiver p x ∗ receiver q y))%I.

  Definition order_spec op (entry : binding Σ H (api_result unit E)) : iProp Σ :=
    (□ ∀ p x items w, ⌜contents arrays ListPayload w x = Some items⌝ -∗
      receiver p x -∗ runtime w None -∗
      run_effect runtime entry p (order_call arrays sort_effect op x items) w
        (λ _ _, receiver p x))%I.

  Definition appended x y items w (out : api_result unit E) after :=
    match out with
    | Returned _ => contents arrays ListPayload after x = Some (items ++ [y])
    | Raised e => index_failure arrays ResizeFailed w e after
    end.

  Lemma run_append entry p q x y items w :
    contents arrays ListPayload w x = Some items ->
    append_spec entry -∗ receiver p x -∗ receiver q y -∗ runtime w None -∗
    run entry (p,q) (λ out, receiver p x ∗ receiver q y ∗
      ∃ after, ⌜appended x y items w out after⌝ ∗ runtime after (pending_error out))%I.
  Proof.
    iIntros (Hitems) "#Hapi Hp Hq Hw".
    iPoseProof ("Hapi" $! p q x y items w with "[//] Hp Hq Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hout) "[[$ $] Hw]". iExists after. iFrame.
    iPureIntro. destruct out as [[]|e]; simpl.
    - by eapply append_contents.
    - inversion Hout; auto.
  Qed.

  Definition append_reverse_result x y items w (out : api_result unit E) after :=
    match out with
    | Returned _ => contents arrays ListPayload after x = Some (y :: rev items)
    | Raised e => index_failure arrays ResizeFailed w e after
    end.

  Definition append_reverse_post p q x y items w out :=
    (receiver p x ∗ receiver q y ∗ ∃ after,
      ⌜append_reverse_result x y items w out after⌝ ∗ runtime after (pending_error out))%I.

  (* The second operation runs only after a successful append. Reversal of
     a known list always succeeds. No stability of the old world is needed. *)
  Lemma run_append_reverse append reverse p q x y items w :
    contents arrays ListPayload w x = Some items ->
    append_spec append -∗ order_spec ReverseList reverse -∗
    receiver p x -∗ receiver q y -∗ runtime w None -∗
    run append (p,q) (λ out,
      match out with
      | Returned _ => run reverse p (append_reverse_post p q x y items w)
      | Raised e => append_reverse_post p q x y items w (Raised e)
      end).
  Proof.
    iIntros (Hitems) "Happend #Hreverse Hp Hq Hw".
    iPoseProof (run_append append p q x y items w Hitems with "Happend Hp Hq Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "(Hp & Hq & H)".
    iDestruct "H" as (mid Hout) "Hw". destruct out as [[]|e].
    - iPoseProof ("Hreverse" $! p x (items ++ [y]) mid with "[//] Hp Hw") as "H".
      iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (after Horder) "[Hp Hw]".
      rewrite /append_reverse_post. iFrame "Hp Hq". iExists after. iFrame.
      iPureIntro. inversion Horder as [last _ [_ Hlast]| |]; subst; try discriminate.
      rewrite rev_app_distr in Hlast. exact Hlast.
    - rewrite /append_reverse_post. iFrame "Hp Hq". iExists mid. by iFrame.
  Qed.

  Variable tables : table_model W O E.

  Definition key_spec action :=
    keyed_spec runtime receiver receiver (λ w x _, table_allowed tables action w x)
      (key_call tables action).
  Definition set_add_spec :=
    keyed_spec runtime receiver receiver (λ w x _, mutable_set tables w x) (add_key tables).
  Definition set_clear_spec :=
    clear_spec runtime receiver (mutable_set tables) (empty_set tables).
  Definition set_pop_spec :=
    collection_spec runtime receiver (mutable_set tables) (pop_key tables).
End Mutation.
