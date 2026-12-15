From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Errors Raise ExceptionSetup.
From SnakeEyes.Iris Require Import Contract Raise ExceptionSetup.
From SnakeEyes.CAPI Require Import Reference CString Exception Binding ObjectCall Raise.

Section Setup.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : setup_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable exception_ref : loc -> E -> iProp Σ.
  Let live := live_argument receiver.
  Local Notation ptr := (loc * Qp)%type.

  Definition octets (p : ptr) := cstring_fraction p.1 p.2.

  Definition create_api (api : loc) :=
    create_spec model runtime octets live
      (object_binding owned_ref (λ p : ptr * loc * loc,
        Call (Val api) [Val p.1.1.1; Val p.1.2; Val p.2])).

  Definition document_api (api : loc) :=
    document_spec model runtime octets optional_cstring_fraction live
      (object_binding owned_ref (λ p : ptr * ptr * loc * loc,
        Call (Val api) [Val p.1.1.1.1; Val p.1.1.2.1; Val p.1.2; Val p.2])).

  Definition import_call (api : loc) (p : loc * loc * loc) :=
    Call (Val api) [Val p.1.1; Val p.1.2; Val p.2].

  Definition import_api api := import_spec model runtime live (null_binding (import_call api)).

  Definition subclass_api (api : loc) :=
    subclass_spec model runtime live receiver
      (null_binding (λ p : loc * loc * loc * loc,
        Call (Val api) [Val p.1.1.1; Val p.1.1.2; Val p.1.2; Val p.2])).

  Definition captured p msg w v : iProp Σ :=
    (live p msg ∗ ∃ e after,
      ⌜set_import model msg None None w e after⌝ ∗
      exception_reference exception_ref (Some e) v ∗ runtime after None)%I.

  Lemma wp_start_capture api take p msg w :
    import_api api -∗ get_raised_spec runtime exception_ref take -∗
    live p msg -∗ runtime w None -∗
    WP Call (Val api) [Val p; Val NULL_loc; Val NULL_loc] {{ v,
      ⌜val_to_loc v = Some NULL_loc⌝ ∗
      WP Call (Val take) [] {{ captured p msg w }} }}.
  Proof.
    iIntros "Hapi Htake Hp Hw".
    iPoseProof (wp_capture_pending runtime (arguments live) (arguments live)
      (λ x, set_import model x.1.1 x.1.2 x.2) exception_ref
      (import_call api) take (p,NULL_loc,NULL_loc) (msg,None,None) w
      with "Hapi Htake [Hp] Hw") as "Hcall"; first by iFrame.
    iApply (wp_wand with "Hcall"). iIntros (v) "[$ Hcall]".
    iApply (wp_wand with "Hcall"). iIntros (z) "[[$ _] $]".
  Qed.

  Let view := exceptions (errors (raising_model model)).
  Definition created full w v : iProp Σ :=
    (∃ out after,
      ⌜new_exception model Plain full None None w out after⌝ ∗
      ⌜match out with
        | Returned cls => class_valid view after cls /\
            subclass view after cls (root_exception model) = true
        | Raised _ => True
        end⌝ ∗ new_ref_result runtime owned_ref out after v)%I.

  Lemma wp_create_default api p full w :
    create_api api -∗ octets p full -∗ runtime w None -∗
    WP Call (Val api) [Val p.1; Val NULL_loc; Val NULL_loc] {{ v,
      octets p full ∗ created full w v }}.
  Proof.
    iIntros "Hapi Hp Hw".
    iPoseProof (run_default model runtime octets live
      (object_binding owned_ref (λ a : ptr * loc * loc,
        Call (Val api) [Val a.1.1.1; Val a.1.2; Val a.2]))
      (p,NULL_loc,NULL_loc) full w with "Hapi [Hp] Hw") as "Hcall"; first by iFrame.
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out) "(Href & [$ _] & H)".
    iDestruct "H" as (after Hnew Hclass) "Hw".
    iExists out, after. iSplit; first done. iSplit; first done.
    destruct out; by iFrame.
  Qed.
End Setup.
