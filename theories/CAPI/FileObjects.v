From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Integral FileObjects.
From SnakeEyes.Iris Require Import Contract FileObjects.
From SnakeEyes.CAPI Require Import Unary Indexed CString Reference Binding ObjectCall Status.

Record open_args := Args {
  c_fd : val;
  c_name : loc;
  c_mode : loc * Qp;
  c_buffering : val;
  c_encoding : loc * Qp;
  c_errors : loc * Qp;
  c_newline : loc * Qp;
  c_closefd : val
}.

Definition int_arg v n := val_to_Z v i32 = Some n.
Definition open_call (api : loc) args : expr :=
  Call (Val api) [Val (c_fd args); Val (c_name args); Val (c_mode args).1;
    Val (c_buffering args); Val (c_encoding args).1; Val (c_errors args).1;
    Val (c_newline args).1; Val (c_closefd args)].

Section Files.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : file_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Let live := live_argument receiver.

  Definition request args req : iProp Σ :=
    (⌜int_arg (c_fd args) (descriptor req) ∧ int_arg (c_buffering args) (buffering req) ∧
       (∃ n, int_arg (c_closefd args) n ∧ closefd req = negb (n =? 0)%Z)⌝ ∗
      optional_cstring_fraction (c_mode args) (mode req) ∗
      optional_cstring_fraction (c_encoding args) (encoding req) ∗
      optional_cstring_fraction (c_errors args) (errors req) ∗
      optional_cstring_fraction (c_newline args) (newline req))%I.

  Definition open_api (api : loc) :=
    open_spec model runtime request (object_binding owned_ref (open_call api)).

  Definition descriptor_api (api : loc) :=
    descriptor_spec model runtime receiver (max_int i32) (int_binding id (call_ptr api)).

  Definition read_entry (api : loc) : binding Σ (loc * val) val :=
    projected_binding (λ a : loc * val, call_index api a.1 a.2) id.

  Definition line_api (api : loc) :=
    line_spec model runtime live int_arg
      (Iris.ObjectCall.owned_binding pointer_value owned_ref (read_entry api)).

  Definition write_entry (api : loc) : binding Σ (loc * loc * val) (api_result unit E) :=
    int_binding status_code (λ a : loc * loc * val, Call (Val api) [Val a.1.1; Val a.1.2; Val a.2]).

  Definition object_api (api : loc) :=
    object_spec model runtime live int_arg (write_entry api).

  Definition text_api (api : loc) :=
    text_spec model runtime live (λ p : loc * Qp, cstring_fraction p.1 p.2)
      (int_binding status_code (λ a : loc * Qp * loc, Call (Val api) [Val a.1.1; Val a.2])).

  Lemma wp_direct_fd api h x n w :
    integer_payload (integers model) w x = Some n ->
    is_bool model w x = false -> 0 <= n <= max_int i32 ->
    descriptor_api api -∗ receiver h x -∗ runtime w None -∗
    WP call_ptr api h {{ v, ⌜val_to_Z v i32 = Some n⌝ ∗ receiver h x ∗ runtime w None }}.
  Proof.
    iIntros (Hx Hb Hn) "Hapi Hh Hw".
    iPoseProof (run_direct_fd model runtime receiver (max_int i32) (int_binding id (call_ptr api))
      h x n w Hx Hb Hn with "Hapi Hh Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H". iDestruct "H" as (out Hv) "(-> & $ & $)". done.
  Qed.

  Definition borrow_line := use_owned live owned_ref wp_if_precond.

  Definition echo_start write drop h f w v : iProp Σ :=
    (∃ line, ⌜val_to_loc v = Some line⌝ ∗ wp_if_precond line ∗
      ((⌜line = NULL_loc⌝ ∗ ∃ e, echo_post model runtime live h f w (Raised e)) ∨
       (⌜line.2 ≠ 0⌝ ∗
        WP Call (Val write) [Val line; Val h; Val (i2v 1 i32)] {{ z, ∃ out,
          ⌜val_to_Z z i32 = Some (encode_result status_code (-1) out).1⌝ ∗
          WP Call (Val drop) [Val v] {{ _, echo_post model runtime live h f w out }} }})))%I.

  Lemma wp_echo_start get write drop h f w :
    line_api get -∗ object_api write -∗ decref_spec runtime owned_ref (release model) drop -∗
    borrow_line -∗ live h (Some f) -∗ runtime w None -∗
    WP call_index get h (i2v 0 i32) {{ echo_start write drop h f w }}.
  Proof.
    iIntros "Hget Hwrite Hdrop Hborrow Hh Hw".
    iEval (rewrite decref_spec_equiv) in "Hdrop".
    iPoseProof (run_echo model runtime live int_arg pointer_value owned_ref wp_if_precond
      (read_entry get) (write_entry write) (projected_binding (λ v, Call (Val drop) [Val v]) (λ _, tt))
      h f (i2v 0 i32) (i2v 1 i32) w with "Hget Hwrite Hdrop Hborrow Hh Hw")
      as "Hcall"; [done|done|].
    iApply (wp_wand with "Hcall"). iIntros (v) "[[%Hv Herror]|H]".
    - iExists NULL_loc. iSplit; first done. iSplitR; first iApply wp_if_precond_null.
      iLeft. by iFrame.
    - iDestruct "H" as (p [Hv Hnz]) "[Htest Hcall]". iExists p.
      iSplit; first done. iFrame "Htest". iRight. iSplit; first done. done.
  Qed.
End Files.
