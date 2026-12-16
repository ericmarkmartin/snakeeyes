From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result VectorCall VariadicCalls.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Forward Stack VariadicCalls ObjectArguments.
From SnakeEyes.Examples.VariadicCalls Require Import Code.
Local Open Scope string_scope.

Section Objects.
  Context {W Key Slot E : Type} `{Countable Id, !refinedcG Σ}.
  Variable v : vector_model W Id Key Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Local Notation objects := (sentinel_api v runtime receiver owned).
  Local Notation client_spec := (sentinel_client v runtime receiver owned).

  Lemma wp_vector_zero client api :
    fntbl_entry client (impl_client_zero api) -∗
    objects FunctionEntry 1 api -∗ client_spec FunctionEntry 1 client.
  Proof.
    iIntros "#Hfn #Hapi !>" (args loans w Hok) "Hloans Hw".
    iPoseProof ("Hapi" $! args loans w with "[//] Hloans Hw") as "Hcall".
    destruct Hok as [Harity _]. destruct args as [|a [|b tail]]; try done.
    iApply (wp_unary with "Hfn"). iIntros (x blocks Hx) "Hx".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hx with "Hx"). iIntros "Hx".
    iApply (wp_cast_loc _ _ NULL_loc); first apply val_to_of_loc. iNext.
    iApply (wp_wand with "Hcall"). iIntros (r) "Hr". iApply wps_return.
    iFrame "Hr". by iApply (forget_pointer with "Hx").
  Qed.

  Lemma wp_vector_one client api :
    fntbl_entry client (impl_client_one api) -∗
    objects FunctionEntry 2 api -∗ client_spec FunctionEntry 2 client.
  Proof.
    iIntros "#Hfn #Hapi !>" (args loans w Hok) "Hloans Hw".
    iPoseProof ("Hapi" $! args loans w with "[//] Hloans Hw") as "Hcall".
    destruct Hok as [Harity _]. destruct args as [|a [|b [|c tail]]]; try done.
    iApply (wp_pair with "Hfn"). iIntros (x y blocks Hx Hy) "Hx Hy".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hx with "Hx"). iIntros "Hx".
    iApply (wp_ptr_local _ _ _ Hy with "Hy"). iIntros "Hy".
    iApply (wp_cast_loc _ _ NULL_loc); first apply val_to_of_loc. iNext.
    iApply (wp_wand with "Hcall"). iIntros (r) "Hr". iApply wps_return.
    iFrame "Hr". iSplitL "Hx"; first by iApply (forget_pointer with "Hx").
    by iApply (forget_pointer with "Hy").
  Qed.

  Local Lemma wp_terminated_three kind client api :
    fntbl_entry client (impl_client_two api) -∗
    objects kind 3 api -∗ client_spec kind 3 client.
  Proof.
    iIntros "#Hfn #Hapi !>" (args loans w Hok) "Hloans Hw".
    iPoseProof ("Hapi" $! args loans w with "[//] Hloans Hw") as "Hcall".
    destruct Hok as [Harity _]. destruct args as [|a [|b [|c [|d tail]]]]; try done.
    iApply (wp_three _ PtrOp with "Hfn"); first apply val_of_loc_n_length.
    iIntros (x y z blocks Hx Hy Hz) "Hx Hy Hz".
    rewrite /three_env /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hx with "Hx"). iIntros "Hx".
    iApply (wp_ptr_local _ _ _ Hy with "Hy"). iIntros "Hy".
    iApply (wp_ptr_local _ _ _ Hz with "Hz"). iIntros "Hz".
    iApply (wp_cast_loc _ _ NULL_loc); first apply val_to_of_loc. iNext.
    iApply (wp_wand with "Hcall"). iIntros (r) "Hr". iApply wps_return.
    iFrame "Hr". iSplitL "Hx"; first by iApply (forget_pointer with "Hx").
    iSplitL "Hy"; first by iApply (forget_pointer with "Hy").
    by iApply (forget_pointer with "Hz").
  Qed.

  Theorem wp_vector_two client api :
    fntbl_entry client (impl_client_two api) -∗
    objects FunctionEntry 3 api -∗ client_spec FunctionEntry 3 client.
  Proof. apply wp_terminated_three. Qed.

  Theorem wp_vector_method client api :
    fntbl_entry client (impl_client_method api) -∗
    objects MethodEntry 3 api -∗ client_spec MethodEntry 3 client.
  Proof. apply wp_terminated_three. Qed.

End Objects.

Section Clients.
  Context {W Key Slot E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : variadic_model W Id Key Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Local Notation objects := (objects_api m runtime receiver owned).
  Local Notation client_spec := (objects_client m runtime receiver owned).
  Local Notation function_spec := (function_api m runtime receiver owned).

  Lemma wp_zero client api :
    fntbl_entry client (impl_client_zero api) -∗
    objects FunctionEntry 1 api -∗ client_spec FunctionEntry 1 client.
  Proof.
    rewrite -(api_exact (vectors m) runtime receiver owned m FunctionEntry 1 api eq_refl)
      -(client_exact (vectors m) runtime receiver owned m FunctionEntry 1 client eq_refl).
    exact (wp_vector_zero (vectors m) runtime receiver owned client api).
  Qed.

  Lemma wp_one client api :
    fntbl_entry client (impl_client_one api) -∗
    objects FunctionEntry 2 api -∗ client_spec FunctionEntry 2 client.
  Proof.
    rewrite -(api_exact (vectors m) runtime receiver owned m FunctionEntry 2 api eq_refl)
      -(client_exact (vectors m) runtime receiver owned m FunctionEntry 2 client eq_refl).
    exact (wp_vector_one (vectors m) runtime receiver owned client api).
  Qed.

  Theorem wp_two client api :
    fntbl_entry client (impl_client_two api) -∗
    objects FunctionEntry 3 api -∗ client_spec FunctionEntry 3 client.
  Proof.
    rewrite -(api_exact (vectors m) runtime receiver owned m FunctionEntry 3 api eq_refl)
      -(client_exact (vectors m) runtime receiver owned m FunctionEntry 3 client eq_refl).
    exact (wp_vector_two (vectors m) runtime receiver owned client api).
  Qed.

  Theorem wp_method client api :
    fntbl_entry client (impl_client_method api) -∗
    objects MethodEntry 3 api -∗ client_spec MethodEntry 3 client.
  Proof.
    rewrite -(api_exact (vectors m) runtime receiver owned m MethodEntry 3 api eq_refl)
      -(client_exact (vectors m) runtime receiver owned m MethodEntry 3 client eq_refl).
    exact (wp_vector_method (vectors m) runtime receiver owned client api).
  Qed.

  Lemma wp_empty client api :
    fntbl_entry client (impl_client_empty api) -∗ function_spec 0 api -∗ function_spec 0 client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h s f x key how args loans w Hok) "Hs Hf Hloan Hown Hw".
    iPoseProof ("Hapi" $! h s f x key how args loans w with "[//] Hs Hf Hloan Hown Hw") as "Hcall".
    destruct Hok as [Harity _]. destruct args; last done. by iApply (wp_forward_pair with "Hfn").
  Qed.

  Lemma wp_format client api :
    fntbl_entry client (impl_client_format api) -∗ function_spec 1 api -∗ function_spec 1 client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h s f x key how args loans w Hok) "Hs Hf Hloan Hown Hw".
    iPoseProof ("Hapi" $! h s f x key how args loans w with "[//] Hs Hf Hloan Hown Hw") as "Hcall".
    destruct Hok as [Harity _]. destruct args as [|a [|b tail]]; try done.
    iApply (wp_forward_three _ _ PtrOp with "Hfn Hcall"); [apply val_of_loc_n_length|apply mem_cast_id_loc].
  Qed.

  Lemma wp_pair_format client api :
    fntbl_entry client (impl_client_pair api) -∗ function_spec 2 api -∗ function_spec 2 client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h s f x key how args loans w Hok) "Hs Hf Hloan Hown Hw".
    iPoseProof ("Hapi" $! h s f x key how args loans w with "[//] Hs Hf Hloan Hown Hw") as "Hcall".
    destruct Hok as [Harity _]. destruct args as [|a [|b [|c tail]]]; try done.
    iApply (wp_forward [("fn",PtrOp);("fmt",PtrOp);("x",PtrOp);("y",PtrOp)] client api
      [val_of_loc h; val_of_loc f.1; val_of_loc a.2.1; val_of_loc b.2.1] with "Hfn Hcall");
      [check_forwarder|check_arguments].
  Qed.

  Lemma wp_named client api :
    fntbl_entry client (impl_client_named api) -∗
    method_api m runtime receiver owned 1 api -∗ method_api m runtime receiver owned 1 client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h s f x key how args loans w Hok) "Hs Hf Hloan Hown Hw".
    iPoseProof ("Hapi" $! h s f x key how args loans w with "[//] Hs Hf Hloan Hown Hw") as "Hcall".
    destruct Hok as [Harity _]. destruct args as [|a [|b tail]]; try done.
    iApply (wp_forward [("obj",PtrOp);("name",PtrOp);("fmt",PtrOp);("x",PtrOp)] client api
      [val_of_loc h; val_of_loc s.1; val_of_loc f.1; val_of_loc a.2.1] with "Hfn Hcall");
      [check_forwarder|check_arguments].
  Qed.
End Clients.

From SnakeEyes.Runtime Require Import Calls StackCall ArgumentStack RepeatCall.
From SnakeEyes.Iris Require Import ArgumentList ReuseInput.
From SnakeEyes.CAPI Require Import Reference BuildValue ArgumentStack RepeatCall.

Section Repetitions.
  Context {W Key Slot E : Type} `{Countable Id, !refinedcG Σ}.
  Variable v : vector_model W Id Key Slot E.
  Variable mem : stack_memory W E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receive owned : loc -> Id -> iProp Σ.
  Local Notation objects := (stack_api v mem runtime receive owned).
  Local Notation ref := (live receive).
  Local Notation result := (object_post runtime owned).

  Theorem wp_six client api p x w :
    fntbl_entry client (impl_client_six api) -∗ objects FunctionEntry 7 api -∗
    ref p x -∗ runtime w None -∗
    WP call_ptr client p {{ out, ref p x ∗
      result (invoke_stack v mem FunctionEntry [x;x;x;x;x;x;x] w) out }}.
  Proof.
    iIntros "#Hfn #Hapi Hp Hw".
    iPoseProof (wp_stack v mem runtime receive owned FunctionEntry 7 api
      [(p,x);(p,x);(p,x);(p,x);(p,x);(p,x);(p,x)] [(p,x)] w
      with "Hapi [Hp] Hw") as "Hcall".
    { done. }
    { done. }
    { intros a. rewrite !elem_of_cons. tauto. }
    { done. }
    { by iFrame. }
    iApply (wp_unary with "Hfn"). iIntros (slot blocks Hslot) "Hs".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    do 7 (iApply (wp_ptr_local _ _ _ Hslot with "Hs"); iIntros "Hs").
    iApply (wp_cast_loc _ _ NULL_loc); first apply val_to_of_loc. iNext.
    iApply (wp_wand with "Hcall"). iIntros (out) "[[Hp _] Hr]".
    iApply wps_return. iFrame "Hp Hr". by iApply (forget_pointer with "Hs").
  Qed.

  Theorem wp_method_five client api p n x name w :
    is_text (calls v) w name ->
    fntbl_entry client (impl_client_method_five api) -∗ objects MethodEntry 7 api -∗
    ref p x -∗ ref n name -∗ runtime w None -∗
    WP call_pair client p n {{ out, ref p x ∗ ref n name ∗
      result (invoke_stack v mem MethodEntry [x;name;x;x;x;x;x] w) out }}.
  Proof.
    iIntros (Hname) "#Hfn #Hapi Hp Hn Hw".
    iPoseProof (wp_stack v mem runtime receive owned MethodEntry 7 api
      [(p,x);(n,name);(p,x);(p,x);(p,x);(p,x);(p,x)] [(p,x);(n,name)] w
      with "Hapi [Hp Hn] Hw") as "Hcall".
    { done. }
    { done. }
    { intros a. rewrite !elem_of_cons. tauto. }
    { done. }
    { by iFrame. }
    iApply (wp_pair with "Hfn"). iIntros (a b blocks Ha Hb) "Ha Hb".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    do 5 (iApply (wp_ptr_local _ _ _ Ha with "Ha"); iIntros "Ha").
    iApply (wp_cast_loc _ _ NULL_loc); first apply val_to_of_loc. iNext.
    iApply (wp_wand with "Hcall"). iIntros (out) "[[Hp [Hn _]] Hr]".
    iApply wps_return. iFrame "Hp Hn Hr". iSplitL "Ha";
      by iApply forget_pointer.
  Qed.

  Variable release : Id -> option E -> W -> W -> Prop.
  Local Notation route x name := (invoke_stack v mem MethodEntry [x;name;x;x;x;x;x]).

  Theorem wp_method_repeated client fn api drop p n x name w :
    ready_again (route x name) (λ u, is_text (calls v) u name) w ->
    fntbl_entry client (impl_client_method_repeated drop fn) -∗
    fntbl_entry fn (impl_client_method_five api) -∗
    objects MethodEntry 7 api -∗ decref_spec runtime owned release drop -∗
    owned_test owned wp_if_precond -∗
    ref p x -∗ ref n name -∗ runtime w None -∗
    WP call_pair client p n {{ out, ref p x ∗ ref n name ∗
      result (twice (route x name) release w) out }}.
  Proof.
    iIntros (Hready) "Hclient #Hfn #Hapi Hdrop Htest Hp Hn Hw".
    iPoseProof (wp_repeat_pair runtime owned (ref p x ∗ ref n name)%I
      (λ u, is_text (calls v) u name) (route x name) release client fn drop p n w Hready
      with "Hclient [] Hdrop Htest [Hp Hn] Hw") as "H"; last first.
    - iApply (wp_wand with "H"). iIntros (out) "[[$ $] $]".
    - by iFrame.
    - iIntros "!>" (u Hu) "[Hp Hn] Hw".
      iPoseProof (wp_method_five fn api p n x name u Hu with "Hfn Hapi Hp Hn Hw") as "H".
      iApply (wp_wand with "H"). iIntros (out) "($ & $ & $)".
  Qed.
End Repetitions.
