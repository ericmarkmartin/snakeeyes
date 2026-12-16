From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Objects BufferExports Result Codecs StringMutation.
From SnakeEyes.Iris Require Import Ownership StringMutation.
From SnakeEyes.CAPI Require Import Binary Indexed Reference ObjectCall StringMutation.
From SnakeEyes.CPython Require Import GCTrackFrame NoMemoryGuard ReserveState ReserveHeap InitReserve
  ByteArrayHeap ByteArrayAcquire ByteArrayNewFrame ByteArrayNewHeader ByteArrayNewReserve
  ByteArrayCopyTable ByteArrayConcatFrame ByteArrayConcat ByteArrayConcatReserve
  ByteArrayConcatChoices ByteArrayConcatLinked ByteArrayConcatModel ByteArrayConcatPrivate
  ByteArrayConcatPublish.
From SnakeEyes.Examples.StringMutation Require Import Code Proof.

Local Open Scope Z_scope.

Section Api.
  Context `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ loc (export_view Id loc),
    !ghost_mapG Σ nat (list byte)}.
  Variable d : bytearray_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable f : array_get_link.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable env : oom_env.
  Variable c : track_env.
  Variable pool : reserve_env.
  Variable t interp cls mt : loc.
  Variable η : gname.
  Variable e : ac_symbols.
  Variable proxy h : loc.
  Variable x : Id.
  Variable xs : list byte.
  Variable rows : object_heap Id.

  Definition ac_source first := ac_target d γ κ ptr outside f e proxy h x first xs rows.
  Definition ac_operand p obj : iProp Σ :=
    match obj with
    | ACInput forward => ⌜p = ac_select proxy h forward⌝
    | ACProduct _ => False
    end.

  Local Notation machine := (ac_machine env c pool t interp cls mt η ac_source).
  Local Notation owned := (ac_private token η).
  Local Notation model := (ac_model interp xs).
  Local Notation implementation := (ac_services d f token env c pool e).

  Lemma wp_ac_inputs api u r v a b w :
    array_length d x = Z.of_nat (S (length xs)) ->
    fntbl_entry api (ac_body e) -∗ implementation u r v -∗ machine u r w None -∗
    WP call_pair api (ac_select proxy h a) (ac_select proxy h b)
      {{ object_post (machine u r) (owned u)
        (Runtime.StringMutation.concat model (max_int ssize_t) ByteArray (ACInput a) (ACInput b) w) }}.
  Proof.
    iIntros (Hn) "Hfn ([%Hrt [%Hcopy %Hoom]] & Hio & Htables & Hoom)
      (Hsource & Hclass & Hpool & Hlog)".
    iPoseProof (read_array_tables with "Htables") as "Hcalls".
    iApply wp_fupd.
    iApply (wp_wand _ _ _ (ac_result token env c pool t interp cls mt u r
      (ac_source (ac_final a b w)) (ac_pool w) (ac_image xs a b w) (ac_image xs a b w)) _
      with "[-Hlog]").
    { iApply (wp_PyByteArray_Concat token with "Hfn"). iIntros (s) "Hleft Hright".
      iApply (ac_visit_choices with "Hio Hsource Hleft Hright"); first done.
      iIntros "Hviews".
      by iApply (ac_reserve_both with "Hcalls Hoom Hclass Hpool Hviews"). }
    iIntros (val) "Hresult".
    iMod (ac_publish token env c pool t interp cls mt η ac_source u r xs a b w
      with "Hlog Hresult") as "Hpost". by iModIntro.
  Qed.

  (* The caller may use either input on each side. The rooted target and
     the borrowed proxy field are in the runtime across repeated calls. *)
  Theorem wp_array_concat_api api u r v :
    array_length d x = Z.of_nat (S (length xs)) ->
    fntbl_entry api (ac_body e) -∗ implementation u r v -∗
    concat_api model (machine u r) ac_operand (owned u) api.
  Proof.
    iIntros (Hn) "#Hfn #Himpl".
    rewrite /concat_api /concat_spec -object_call_equiv.
    iIntros "!>" ([p q] [left right] w) "[Hp Hq] Hw".
    destruct left as [a|i]; last by iExFalso; iExact "Hp".
    destruct right as [b|j]; last by iExFalso; iExact "Hq".
    iDestruct "Hp" as %->. iDestruct "Hq" as %->.
    iPoseProof (wp_ac_inputs api u r v a b w Hn with "Hfn Himpl Hw") as "Hcall".
    iApply (wp_wand with "Hcall").
    iIntros (val) "Hpost". by iFrame.
  Qed.

  Theorem wp_client_array_concat_api client api u r v :
    array_length d x = Z.of_nat (S (length xs)) ->
    fntbl_entry client (impl_client_array_concat api) -∗
    fntbl_entry api (ac_body e) -∗ implementation u r v -∗
    concat_api model (machine u r) ac_operand (owned u) client.
  Proof.
    iIntros (Hn) "Hclient Hfn Himpl". iApply (wp_concat with "Hclient").
    by iApply (wp_array_concat_api with "Hfn Himpl").
  Qed.
End Api.
