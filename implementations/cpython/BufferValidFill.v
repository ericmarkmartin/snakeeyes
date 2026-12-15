From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects BufferLayout BufferAccess.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Stack Ssize Status Reference BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import BufferFillFrame BufferFillSpace BufferFillOwner BufferFill.

Section ValidFill.
  Context `{!refinedcG Σ} {W O B K T E : Type}.
  Variable m : access_model W O B K T E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable start : B -> loc.
  Variable format : loc -> list Z -> iProp Σ.

  (* A caller that proves both guards false can link the body using
     only the successful helper paths. *)
  Lemma wp_valid_fill env api p h base len ro flags n readonly request obj w :
    index_value len n -> int_value ro (bool_to_Z readonly) -> int_value flags request ->
    bad_flags request = false -> (write_request request && readonly)%bool = false ->
    fntbl_entry api (fill_body env) -∗
    owner_clone runtime receiver owned (fill_retain env) -∗ byte_format runtime format (fill_fmt env) -∗
    live_argument receiver h obj -∗ view_space p -∗ runtime w None -∗
    WP fill_info_call api (p,h,start base,len,ro,flags) {{ v,
      ⌜val_to_Z v i32 = Some 0 ∧ fill_info (buffer_failure m) readonly request w (Returned tt) w⌝ ∗
      live_argument receiver h obj ∗ runtime w None ∗
      initialized owned start format p h obj (byte_buffer base n readonly request) }}.
  Proof.
    iIntros (Hn Hro Hv Hvalid Hwrite) "Hapi Hretain Hfmt Hobj Hspace Hw".
    iPoseProof (wp_fill_frame env api p h (start base) len ro flags n readonly request
      (BufferFill.fill_result m runtime receiver owned start format p h obj base n readonly request w)
      Hn Hro Hv with "Hapi [Hretain Hfmt Hobj Hspace Hw]") as "Hcall".
    { iIntros (frame Hl) "Hstack". iDestruct (storage_bounds with "Hspace") as "#Hp".
      iApply (wps_fill_guards _ _ _ _ _ _ _ _ _ _ _ Hl Hro Hv with "Hp Hstack").
      iIntros "Hstack". rewrite /fill_label Hvalid Hwrite.
      by iApply (wps_fill_success _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hl Hn Hro Hv
        Hvalid Hwrite with "Hretain Hfmt Hstack Hobj Hspace Hw"). }
    iApply (wp_wand with "Hcall"). iIntros (r) "H".
    iDestruct "H" as (out Hr) "[Hobj H]". iDestruct "H" as (after Hout) "[Hw Hinit]".
    have Heq := Hout. rewrite /fill_info Hvalid Hwrite /succeed in Heq.
    destruct Heq as [-> ->]. by iFrame.
  Qed.
End ValidFill.
