From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed Slices Length ContainerSize.
From SnakeEyes.Iris Require Import ReuseInput.
From SnakeEyes.CAPI Require Import Unary Branch Stack Indexed Array Slices Reference ContainerSize Size Exception.
From SnakeEyes.Palladium Require Import ListPop RetryOnce.
From SnakeEyes.Examples.ListPop Require Import Code Operation Calls Normalize UseResult Retry.

Section Client.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : slice_model W O E.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable view : container_view W O (max_int ssize_t).

  (* Both API views must describe the same published list. A strong
     result is transferred to the caller on success. The general
     postcondition retains all cleanup effects on either error path. *)
  Theorem wp_list_pop client get splice size dec p iv n x items w len :
    val_to_Z iv ssize_t = Some n ->
    contents (arrays model) ListPayload w x = Some items ->
    view ListItems w x = Some len -> length_Z len = Z.of_nat (length items) ->
    fntbl_entry client (impl_client_list_pop get splice size dec) -∗
    container_size_spec view runtime receiver ListItems size -∗
    array_read_spec (arrays model) runtime receiver owned live address ListStrong get -∗
    slice_set_spec model runtime receiver true splice -∗ decref_spec runtime owned release dec -∗
    owned_test owned wp_if_precond -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{
      pop_post model release runtime receiver owned p x w (pop_index (length items) n) }}.
  Proof.
    iIntros (Hi Hitems Hview Hlen) "Hfn Hsize Hget Hsplice Hdec Htestable Hp Hw".
    iApply (wp_pop_steps get splice size dec p _ client iv n (length items) Hi with "Hfn").
    by iApply (collect_calls model release runtime receiver owned live address view
      get splice size dec p x items n w len with "Hsize Hget Hsplice Hdec Htestable Hp Hw").
  Qed.

  (* The caller dispatches after the pop commits. The API can call
     back into the runtime both on the size call and on the final drop. *)
  Context {Slot : Type}.
  Variable lookup : W -> O -> option Slot.
  Variable missing : O -> W -> E -> W -> Prop.
  Variable invoke : Slot -> O -> effect W (length_value (max_int ssize_t)) E.

  Theorem wp_list_pop_length client pop get splice size measure dec p iv n x items w len :
    val_to_Z iv ssize_t = Some n ->
    contents (arrays model) ListPayload w x = Some items ->
    view ListItems w x = Some len -> length_Z len = Z.of_nat (length items) ->
    fntbl_entry client (impl_client_list_pop_length measure dec pop) -∗
    fntbl_entry pop (impl_client_list_pop get splice size dec) -∗
    container_size_spec view runtime receiver ListItems size -∗
    array_read_spec (arrays model) runtime receiver owned live address ListStrong get -∗
    slice_set_spec model runtime receiver true splice -∗
    size_spec lookup missing invoke runtime owned measure -∗
    decref_spec runtime owned release dec -∗ owned_test owned wp_if_precond -∗
    receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ v, receiver p x ∗
      measured_post runtime release lookup missing invoke
        (pop_effect model release x (pop_index (length items) n)) w v }}.
  Proof.
    iIntros (Hi Hitems Hview Hlen) "Hfn Hpop Hsize Hget Hslice Hmeasure #Hdec #Htest Hp Hw".
    iApply (wp_use_result runtime owned release lookup missing invoke _ w
      client pop measure dec p iv n _ Hi with "Hfn [Hmeasure] Hdec Htest").
    - by iApply measure_any.
    - by iApply (wp_list_pop pop get splice size dec p iv n x items w len
        Hi Hitems Hview Hlen with "Hpop Hsize Hget Hslice Hdec Htest Hp Hw").
  Qed.
End Client.

(* The generated sq_length body raises through PyErr_NoMemory and
   reports the corresponding signed sentinel to PyObject_Size. *)
Lemma wp_reject_length `{!refinedcG Σ} client api p (R : iProp Σ) :
  fntbl_entry client (impl_client_reject_length api) -∗
  WP Call (Val api) [] {{ _, R }} -∗
  WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some (-1)%Z⌝ ∗ R }}.
Proof.
  iIntros "Hfn Herror". iApply (wp_unary with "Hfn").
  iIntros (a Q Ha) "Ha". iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
  rewrite /subst_stmt /subst_l /subst /=. wps_bind.
  iApply (wp_wand with "Herror"). iIntros (ignored) "HR".
  iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
  wps_bind. iApply wp_operand.
  iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
  iApply (wp_cast_int _ _ (i2v (-1) ssize_t) (-1)); [done|done|]. iNext.
  iApply wps_return. by iFrame.
Qed.

Section Retry.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : slice_model W O E.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable view : container_view W O (max_int ssize_t).
  Variable dismiss : E -> W -> W -> Prop.
  Variable x : O.
  Variable n : Z.
  Variable w : W.

  (* Resolve a negative argument against the current row each time.
     Reentry while releasing the error can change that row. *)
  Definition pop_attempt : effect W O E :=
    λ before out after, ∃ items, contents (arrays model) ListPayload before x = Some items ∧
      pop_effect model release x (pop_index (length items) n) before out after.

  Definition ready_for_pop before :=
    ∃ items len, contents (arrays model) ListPayload before x = Some items ∧
      view ListItems before x = Some len ∧ length_Z len = Z.of_nat (length items).

  Local Notation retried := (retry_once pop_attempt dismiss).
  Hypothesis Hready : ∀ fresh, fresh = w ∨ recovered_state pop_attempt dismiss w fresh ->
    ready_for_pop fresh.

  Theorem wp_retry_pop client clear pop get splice size dec p iv :
    val_to_Z iv ssize_t = Some n ->
    fntbl_entry client (impl_client_retry_pop clear pop) -∗
    fntbl_entry pop (impl_client_list_pop get splice size dec) -∗
    container_size_spec view runtime receiver ListItems size -∗
    array_read_spec (arrays model) runtime receiver owned live address ListStrong get -∗
    slice_set_spec model runtime receiver true splice -∗ decref_spec runtime owned release dec -∗
    clear_spec runtime dismiss clear -∗ owned_test owned wp_if_precond -∗
    receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ v, receiver p x ∗ object_post runtime owned (retried w) v }}.
  Proof.
    iIntros (Hi) "Hclient #Hpop #Hsize #Hget #Hsplice #Hdec Hclear #Htest Hp Hw".
    iApply (wp_retry_at runtime owned pop_attempt dismiss pop p iv w (receiver p x)
      client clear n Hi with "Hclient [] Hclear Htest Hp Hw").
    iIntros "!>" (fresh Hfresh) "Hp Hw".
    destruct (Hready fresh Hfresh) as (items & len & Hitems & Hview & Hlen).
    iPoseProof (wp_list_pop model release runtime receiver owned live address view pop get
      splice size dec p iv n x items fresh len Hi Hitems Hview Hlen
      with "Hpop Hsize Hget Hsplice Hdec Htest Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hrun) "H". iExists out, after. iFrame.
    iPureIntro. by exists items.
  Qed.

  Context {Slot : Type}.
  Variable lookup : W -> O -> option Slot.
  Variable missing : O -> W -> E -> W -> Prop.
  Variable invoke : Slot -> O -> effect W (length_value (max_int ssize_t)) E.

  (* Both translated length wrappers have the same instructions.
     Only the address of the nested operation changes. *)
  Theorem wp_retry_length client retry clear pop get splice size measure dec p iv :
    val_to_Z iv ssize_t = Some n ->
    fntbl_entry client (impl_client_retry_length measure dec retry) -∗
    fntbl_entry retry (impl_client_retry_pop clear pop) -∗
    fntbl_entry pop (impl_client_list_pop get splice size dec) -∗
    container_size_spec view runtime receiver ListItems size -∗
    array_read_spec (arrays model) runtime receiver owned live address ListStrong get -∗
    slice_set_spec model runtime receiver true splice -∗
    size_spec lookup missing invoke runtime owned measure -∗
    decref_spec runtime owned release dec -∗ clear_spec runtime dismiss clear -∗
    owned_test owned wp_if_precond -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ v, receiver p x ∗
      measured_post runtime release lookup missing invoke retried w v }}.
  Proof.
    iIntros (Hi)
      "Hclient Hretry Hpop Hsize Hget Hslice Hmeasure #Hdec Hclear #Htest Hp Hw".
    iApply (wp_use_result runtime owned release lookup missing invoke retried w
      client retry measure dec p iv n _ Hi with "Hclient [Hmeasure] Hdec Htest").
    - by iApply measure_any.
    - by iApply (wp_retry_pop retry clear pop get splice size dec p iv Hi
        with "Hretry Hpop Hsize Hget Hslice Hdec Hclear Htest Hp Hw").
  Qed.
End Retry.
