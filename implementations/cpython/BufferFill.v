From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects BufferLayout BufferAccess.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Stack Ssize Status Reference BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import BufferRequest BufferFillFrame BufferFillSpace
  BufferFillArrays BufferFillOwner BufferFillHeader.

Local Open Scope string_scope.

Section Fill.
  Context `{!refinedcG Σ} {W O B K T E : Type}.
  Variable m : access_model W O B K T E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable start : B -> loc.
  Variable format : loc -> list Z -> iProp Σ.

  Definition fill_dependencies env : iProp Σ :=
    (bad_request_spec runtime (buffer_failure m BadFlags) (fill_bad env) (fill_filename env) 772 ∗
     readonly_spec runtime (buffer_failure m ReadOnly) env ∗
     owner_clone runtime receiver owned (fill_retain env) ∗ byte_format runtime format (fill_fmt env))%I.

  Local Definition fill_result p h obj base n ro request w v : iProp Σ :=
    (∃ out, ⌜val_to_Z v i32 = Some (encode_result status_code (-1) out).1⌝ ∗
      live_argument receiver h obj ∗ ∃ after,
        ⌜fill_info (buffer_failure m) ro request w out after⌝ ∗ runtime after (pending_error out) ∗
        match out with
        | Returned _ => initialized owned start format p h obj (byte_buffer base n ro request)
        | Raised _ => view_space p
        end)%I.

  Lemma wps_fill_success env frame p h base len ro flags n readonly request obj w :
    fill_layout frame -> index_value len n -> int_value ro (bool_to_Z readonly) -> int_value flags request ->
    bad_flags request = false -> (write_request request && readonly)%bool = false ->
    owner_clone runtime receiver owned (fill_retain env) -∗ byte_format runtime format (fill_fmt env) -∗
    fill_stack frame p h (start base) len ro flags -∗ live_argument receiver h obj -∗
    view_space p -∗ runtime w None -∗
    WPs Goto "#2" {{ fill_blocks env frame, fill_post frame (fill_result p h obj base n readonly request w) }}.
  Proof.
    iIntros (Hl Hn Hro Hv Hvalid Hwrite) "#Howner #Hfmt Hstack Hobj Hspace Hw".
    iDestruct (storage_bounds with "Hspace") as "#Hp".
    iPoseProof (open_descriptor with "Hspace") as "Hstorage".
    iApply (wps_fill_header runtime receiver owned format env frame p h (start base)
      len ro flags n readonly request obj w _ Hl Hn Hro Hv
      with "Howner Hfmt Hstack Hobj Hw Hp Hstorage").
    iIntros "(Ha & Hb & Hc & Hd & He & Hf) Hobj Howned Hw Hheader
      (Hdim & Hshape & Hstrides & Hsub & Hint)".
    iApply (wps_fill_shape env frame p n flags request _ Hl Hv with "Hp Ha Hf Hdim Hshape").
    iIntros "Ha Hf Hdim Hshape".
    iApply (wps_fill_strides _ _ _ _ _ _ Hl Hv with "Hp Ha Hf Hstrides").
    iIntros "Ha Hf Hstrides".
    iApply (wps_fill_end _ _ _ _ Hl with "Hp Ha Hsub Hint"). iIntros "Ha Hsub Hint".
    iApply (finish_fill _ _ _ _ _ _ _ _ _ _ _ _ Hl Hn Hro Hv with "[$Ha $Hb $Hc $Hd $He $Hf]").
    iExists (Returned tt). iFrame "Hobj". iSplit; first done. iExists w.
    iSplit; first by iPureIntro; rewrite /fill_info Hvalid Hwrite /succeed.
    iDestruct "Hheader" as "(Howner' & Hbuf & Hlen & Hro & Hitem & Hformat)".
    rewrite /initialized /geometry_fields /byte_buffer /=. by iFrame "Hp ∗".
  Qed.

  Theorem wp_PyBuffer_FillInfo env api :
    fntbl_entry api (fill_body env) -∗ fill_dependencies env -∗
    fill_info_api m runtime receiver owned start format api.
  Proof.
    iIntros "#Hapi (#Hbad & #Herror & #Hretain & #Hfmt) !>"
      (p h q len ro flags obj base n readonly request w (-> & Hn & _ & Hro & Hv))
      "Hobj Hspace Hw".
    iApply (wp_fill_frame env api p h (start base) len ro flags n readonly request
      (fill_result p h obj base n readonly request w) Hn Hro Hv with "Hapi").
    iIntros (frame Hl) "Hstack". iDestruct (storage_bounds with "Hspace") as "#Hp".
    iApply (wps_fill_guards _ _ _ _ _ _ _ _ _ _ _ Hl Hro Hv with "Hp Hstack").
    iIntros "Hstack". rewrite /fill_label. destruct (bad_flags request) eqn:Hflags.
    - fill_jump. iApply (wps_bad_request with "Hbad Hw"). iIntros (e after Herr) "Hw".
      iApply (finish_fill _ _ _ _ _ _ _ _ _ _ _ _ Hl Hn Hro Hv with "Hstack").
      iExists (Raised e). iFrame "Hobj". iSplit; first done. iExists after. iFrame "Hw Hspace".
      iPureIntro. rewrite /fill_info Hflags. by exists e.
    - destruct (write_request request && readonly)%bool eqn:Hwrite.
      + fill_jump. iPoseProof (wp_readonly with "Herror Hw") as "Hcall".
        iApply (wps_raise_status with "Hcall"). iIntros (e after Herr) "Hw".
        iApply (finish_fill _ _ _ _ _ _ _ _ _ _ _ _ Hl Hn Hro Hv with "Hstack").
        iExists (Raised e). iFrame "Hobj". iSplit; first done. iExists after. iFrame "Hw Hspace".
        iPureIntro. rewrite /fill_info Hflags Hwrite. by exists e.
      + by iApply (wps_fill_success _ _ _ _ _ _ _ _ _ _ _ _ _ Hl Hn Hro Hv Hflags Hwrite
          with "Hretain Hfmt Hstack Hobj Hspace Hw").
  Qed.
End Fill.
