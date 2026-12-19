From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Errors Evaluation.
Require SnakeEyes.Runtime.EvalStages SnakeEyes.Runtime.ExtendedStages SnakeEyes.Iris.ExtendedBinding.
From SnakeEyes.Iris Require Import Contract Effects Evaluation.
From SnakeEyes.CAPI Require Import Unary Binary Stack Forward Reference Exception ObjectCall Evaluation EvalBinding ExtendedBinding.
From SnakeEyes.CAPI Require Import Errors OptionalObject StackArgs
  OptionalBranches OnAbsent RequiredResult CheckedEvaluation.
From SnakeEyes.Examples.Evaluation Require Import Code.

Lemma checked_shape api probe report :
  on_absent parameters_ex "result" (impl_client_checked_extended report probe api)
    api probe report.
Proof. unfold on_absent, branches, parameters_ex. check_local. Qed.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W A O E : Type}.
  Variable m : evaluator W A O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Lemma wp_eval_dispatch model condition client api :
    fntbl_entry client (impl_client_eval api) -∗
    compact runtime receiver owned (model : EvalStages.profile W A O E) condition api -∗
    compact runtime receiver owned model condition client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([[co g] l] env w Hv) "Harg Hw".
    iPoseProof ("Hapi" $! (co,g,l) env w with "[//] Harg Hw") as "Hcall".
    iApply (wp_forward [("code", PtrOp); ("globals", PtrOp); ("locals", PtrOp)] client api
      [val_of_loc co; val_of_loc g; val_of_loc l] with "Hfn Hcall");
      [check_forwarder|check_arguments].
  Qed.

  Lemma wp_eval client api :
    fntbl_entry client (impl_client_eval api) -∗
    eval_api m runtime receiver owned api -∗ eval_api m runtime receiver owned client.
  Proof.
    rewrite !eval_equiv. exact (wp_eval_dispatch (EvalStages.project m)
      (λ w env,valid m w env Evaluation.empty) client api).
  Qed.

  Lemma wp_extended_dispatch model condition client api :
    fntbl_entry client (impl_client_extended api) -∗
    compact_extended runtime receiver owned (model : ExtendedStages.profile W A O E)
      condition api -∗
    compact_extended runtime receiver owned model condition client.
  Proof.
    iIntros "#Hfn #Hapi !>" (arg [env p] w Hv) "Harg Hw".
    iDestruct (CheckedEvaluation.typed receiver arg (env,p) with "Harg") as "[%Htypes Harg]".
    iPoseProof ("Hapi" $! arg (env,p) w with "[//] Harg Hw") as "Hcall".
    iApply (wp_forward parameters_ex client api (extended_values arg) with "Hfn Hcall");
      [unfold parameters_ex; check_forwarder|exact Htypes].
  Qed.

  Lemma wp_extended client api :
    fntbl_entry client (impl_client_extended api) -∗
    extended_api m runtime receiver owned api -∗ extended_api m runtime receiver owned client.
  Proof.
    rewrite !extended_equiv. exact (wp_extended_dispatch (ExtendedStages.project m)
      (ExtendedBinding.condition m (max_int i32)) client api).
  Qed.

  Variable exception_type : W -> E -> loc.
  Variable errors : error_model W O E.
  Local Notation missing := (set_builtin errors NoMemory).

  Lemma wp_checked_dispatch model condition client api probe report :
    fntbl_entry client (impl_client_checked_extended report probe api) -∗
    compact_extended runtime receiver owned (model : ExtendedStages.profile W A O E)
      condition api -∗
    occurred_spec runtime exception_type probe -∗ builtin_spec errors runtime NoMemory report -∗
    test_objects owned -∗ test_indicator runtime exception_type -∗
    compact_checked runtime receiver owned missing model condition client.
  Proof.
    rewrite no_memory_equiv.
    apply (CheckedEvaluation.wp_dispatch runtime receiver owned exception_type missing model
      condition (impl_client_checked_extended report probe api) client api probe report).
    apply checked_shape.
  Qed.

  Lemma wp_checked_extended client api probe report :
    fntbl_entry client (impl_client_checked_extended report probe api) -∗
    extended_api m runtime receiver owned api -∗
    occurred_spec runtime exception_type probe -∗ builtin_spec errors runtime NoMemory report -∗
    test_objects owned -∗ test_indicator runtime exception_type -∗
    checked_api runtime receiver owned missing m client.
  Proof.
    rewrite extended_equiv -CheckedEvaluation.projection. apply wp_checked_dispatch.
  Qed.

  Lemma wp_frame client api :
    fntbl_entry client (impl_client_frame api) -∗
    frame_api m runtime receiver owned api -∗ frame_api m runtime receiver owned client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h f a w Hv) "Hf Hw".
    iPoseProof ("Hapi" $! h f a w with "[//] Hf Hw") as "Hcall".
    iApply (wp_forward [("frame", PtrOp)] client api [val_of_loc h] with "Hfn Hcall");
      [check_forwarder|check_arguments].
  Qed.

  Lemma wp_frame_ex client api :
    fntbl_entry client (impl_client_frame_ex api) -∗
    frame_ex_api m runtime receiver owned api -∗ frame_ex_api m runtime receiver owned client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h v f a w flag err [Hint Henter]) "Hf Hw".
    iPoseProof ("Hapi" $! h v f a w flag err with "[//] Hf Hw") as "Hcall".
    iApply (wp_forward [("frame", PtrOp); ("flag", IntOp i32)] client api
      [val_of_loc h; v] with "Hfn Hcall"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_resume client api :
    fntbl_entry client (impl_client_resume api) -∗
    frame_ex_api m runtime receiver owned api -∗ frame_api m runtime receiver owned client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h f a w Hv) "Hf Hw".
    have Hz : val_to_Z (i2v 0 i32) i32 = Some 0 by done.
    iPoseProof (run_resume m runtime receiver (λ v n, val_to_Z v i32 = Some n)
      (object_binding owned (call_frame_ex api)) h (i2v 0 i32) f a w
      Hz Hv with "Hapi Hf Hw") as "Hcall".
    iApply (wp_unary with "Hfn"). iIntros (s blocks Hs) "Hs".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local with "Hs"); first done. iIntros "Hs". iApply @wp_value.
    iApply (wp_wand with "Hcall"). iIntros (v) "Hpost".
    iApply wps_return. iFrame "Hpost". by iApply (forget_pointer with "Hs").
  Qed.

  Lemma wp_in_globals client api p q co g w :
    valid m w (Env co g None) Runtime.Evaluation.empty ->
    fntbl_entry client (impl_client_in_globals api) -∗
    eval_api m runtime receiver owned api -∗
    receiver p co -∗ receiver q g -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p co ∗ receiver q g ∗
      object_post runtime owned (eval_code m (Env co g (Some g)) w) v }}.
  Proof.
    iIntros (Hv) "Hfn #Hapi Hp Hq Hw".
    iPoseProof ("Hapi" $! (p,q,NULL_loc) (Env co g None) w with "[] [Hp Hq] Hw")
      as "Hcall"; [done|by iFrame|].
    iApply (wp_pair with "Hfn"). iIntros (s t blocks Hs Ht) "Hs Ht".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local with "Hs"); first done. iIntros "Hs".
    iApply (wp_ptr_local with "Ht"); first done. iIntros "Ht". iApply @wp_value.
    iApply (wp_wand with "Hcall"). iIntros (v) "H". iDestruct "H" as (out) "[Hr H]".
    iDestruct "H" as (after Hrun) "((Hp & Hq & _) & Hw)".
    iApply wps_return.
    iDestruct (forget_pointer _ _ Hs with "Hs") as "Hs".
    iDestruct (forget_pointer _ _ Ht with "Ht") as "Ht".
    iFrame "Hs Ht Hp Hq". iExists out, after. iSplit; first done. destruct out; by iFrame.
  Qed.

  Variable owned_exception : loc -> E -> iProp Σ.
  Local Notation post := (capture_post m runtime receiver owned owned_exception).

  Lemma wp_capture client api take p q co g w :
    valid m w (Env co g None) Runtime.Evaluation.empty ->
    fntbl_entry client (impl_client_capture take api) -∗
    eval_api m runtime receiver owned api -∗
    get_raised_spec runtime owned_exception take -∗ test_owned owned -∗
    receiver p co -∗ receiver q g -∗ runtime w None -∗
    WP call_pair client p q {{ post (p,q,NULL_loc) (Env co g None) w }}.
  Proof.
    iIntros (Hv) "Hfn Hapi Htake Htest Hp Hq Hw".
    iPoseProof (wp_capture_start m runtime receiver owned owned_exception api take
      (p,q,NULL_loc) (Env co g None) w Hv with "Hapi Htake Htest [Hp Hq] Hw")
      as "Hstart"; first by iFrame.
    iApply (wp_call (val_of_loc client) [val_of_loc p; val_of_loc q] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (params ls Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (r rest ->) "[Hr Hrest]".
      iDestruct (big_sepL2_nil_inv_r with "Hrest") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? last ? Hb Hlast]; subst. inversion Hlast; subst.
      simpl. iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ r ↦|void*| ∗
        post (p,q,NULL_loc) (Env co g None) w v)%I).
      iSplitL "Ha Hb Hr Hstart"; last first.
      { iIntros (v) "(Ha & Hb & Hr & H)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local with "Ha"); first done. iIntros "Ha".
      iApply (wp_ptr_local with "Hb"); first done. iIntros "Hb". iApply @wp_value.
      iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
      iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
      iApply (wp_wand with "Hstart"). iIntros (v) "H".
      iDestruct "H" as (obj Hobj) "[Htest H]".
      have Hwidth : has_layout_val v void* by apply val_to_loc_length; eauto.
      have Hcast : mem_cast_id v PtrOp by intros st'; rewrite /mem_cast /= Hobj.
      iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hr"). iIntros (Hr) "Hr".
      wps_bind. iApply (wp_deref with "Hr"); [by right|apply val_to_of_loc|exact Hr|exact Hwidth|].
      iNext. iIntros (st) "Hr". rewrite Hcast. iApply (wps_if_ptr with "Htest"); first done.
      iDestruct "H" as "[[%Hnz Hpost]|[-> Htake]]".
      + rewrite bool_decide_true; last by intros ->.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind.
        iApply (wp_deref with "Hr"); [by right|apply val_to_of_loc|exact Hr|exact Hwidth|].
        iNext. iIntros (st2) "Hr". rewrite Hcast. iApply wps_return.
        iFrame "Ha Hb Hpost". iExists v. by iFrame.
      + rewrite bool_decide_false; last by intros H; apply H.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply (wp_wand with "Htake"). iIntros (z) "Hpost".
        iApply wps_return. iFrame "Ha Hb Hpost". iExists v. by iFrame.
  Qed.
End Clients.

From SnakeEyes.CAPI Require Import ArgumentPlan RetryPlan.

Definition retry_parameters : list parameter :=
  [("code", PtrOp); ("globals", PtrOp); ("values", PtrOp); ("keywords", PtrOp);
   ("kwdefs", PtrOp); ("closure", PtrOp); ("replacement", PtrOp); ("previous", PtrOp)].

Definition retry_plan : plan :=
  Plan [Slot 0 PtrOp; Slot 1 PtrOp; Literal (val_of_loc NULL_loc);
        Slot 2 PtrOp; Literal (i2v 1 i32); Slot 3 PtrOp; Literal (i2v 2 i32);
        Slot 2 PtrOp; Literal (i2v 2 i32); Slot 4 PtrOp; Slot 5 PtrOp]
    7 3 6 2.

Definition retry_values (co g values keys kw cell fresh saved : loc) : list val :=
  val_of_loc <$> [co;g;values;keys;kw;cell;fresh;saved].

Definition retry_arguments co g values keys kw cell :=
  Extended (co,g,NULL_loc) values (i2v 1 i32) keys (i2v 2 i32)
    values (i2v 2 i32) kw cell.

Lemma retry_shape take checked :
  retries retry_parameters retry_plan "result" (impl_client_retry_keywords take checked)
    checked take.
Proof. unfold retries, retry_parameters, retry_plan. check_local. Qed.

Lemma retry_valid co g values keys kw cell fresh saved :
  RetryPlan.valid retry_plan retry_parameters
    (retry_values co g values keys kw cell fresh saved) saved keys fresh.
Proof.
  split; first by repeat (constructor; first apply pointer_arg).
  split.
  - repeat constructor; eexists; reflexivity.
  - unfold selects. repeat split; eexists; reflexivity.
Qed.

Lemma wp_retry_dispatch `{!refinedcG Σ} client checked take co g values keys kw cell
    fresh saved (Φ : val -> iProp Σ) :
  let vs := retry_values co g values keys kw cell fresh saved in
  fntbl_entry client (impl_client_retry_keywords take checked) -∗
  WP call_extended checked (retry_arguments co g values keys kw cell)
    {{ RetryPlan.branch retry_plan checked take saved keys fresh vs Φ }} -∗
  WP Call (Val client) (Val <$> vs) {{ Φ }}.
Proof.
  intros vs. exact (wp_retry retry_parameters retry_plan "result"
    (impl_client_retry_keywords take checked) checked take client vs saved keys fresh Φ
    (retry_shape take checked) (retry_valid _ _ _ _ _ _ _ _)).
Qed.
