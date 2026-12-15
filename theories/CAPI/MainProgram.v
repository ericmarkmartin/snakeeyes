From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Metadata Embedding MainProgram.
From SnakeEyes.Iris Require Import Contract Embedding MainProgram.
From SnakeEyes.CAPI Require Import Binding CString PointerArray SysArgv.

Record vector := Vector {
  base : loc;
  share : Qp;
  original : list loc
}.

Definition argc v (args : list text) := val_to_Z v i32 = Some (Z.of_nat (length args)).
Definition main_call (api : loc) (a : val * vector) :=
  Call (Val api) [Val a.1;Val (base a.2)].

Section Storage.
  Context `{!refinedcG Σ}.
  Definition string_loan which :=
    match which with WideInput => wide_string | BytesInput => cstring_fraction end.

  Definition strings which a (args : list text) :=
    ([∗ list] h; s ∈ original a; args, string_loan which h (share a) s)%I.

  (* Py_Main may replace entries in the array. The caller retains
     the original strings independently, including repeated aliases. *)
  Definition inputs which a args :=
    (pointer_array (base a) 1 (original a) ∗ strings which a args)%I.

  Definition returned which a args :=
    (∃ ps, ⌜length ps = length args⌝ ∗ pointer_array (base a) 1 ps ∗ strings which a args)%I.

  Lemma preserve_vector which a args :
    inputs which a args -∗ returned which a args.
  Proof.
    iIntros "[Harray Hstrings]". iDestruct (big_sepL2_length with "Hstrings") as %Hlen.
    iExists (original a). by iFrame.
  Qed.

  Lemma previous_argument which a args i p word :
    original a !! i = Some p -> args !! i = Some word ->
    returned which a args -∗ string_loan which p (share a) word ∗
      (string_loan which p (share a) word -∗ returned which a args).
  Proof.
    iIntros (Hptr Hword) "H". iDestruct "H" as (ps Hlen) "[Harray Hstrings]".
    iDestruct (big_sepL2_lookup_acc _ _ _ _ _ _ Hptr Hword with "Hstrings") as "[$ Hback]".
    iIntros "H". iExists ps. iFrame "Harray". iSplit; first done. by iApply "Hback".
  Qed.

  Definition entry api :=
    caesium_binding (main_call api) (λ v result, val_to_Z v i32 = Some (code result)).

  Context {W T I F : Type}.
  Variable m : launcher W T I F.
  Variable ops : process_ops Σ W T I.
  Variable returning : argv_kind -> paths -> list text -> W -> iProp Σ.

  Definition main_api kind api :=
    main_spec m ops argc inputs returned returning kind (entry api).

  Lemma wp_missing_command api a program stale settings w :
    let words := [program;ascii "-c"] in
    main_api WideInput api -∗ inputs WideInput a words -∗
    process (host m) ops (Dormant stale settings) w -∗ returning WideInput settings words w -∗
    WP main_call api (i2v 2 i32,a) {{ v, ⌜val_to_Z v i32 = Some 2⌝ ∗ returned WideInput a words ∗
      ∃ after, process (host m) ops (Dormant false empty_paths) after }}.
  Proof.
    iIntros (words) "Hapi Hargs Hstate Hsafe".
    iPoseProof (run_shortcut m ops argc inputs returned returning WideInput (entry api)
      (i2v 2 i32) a words words UsageError stale settings w
      with "Hapi Hargs Hstate Hsafe") as "H"; try done.
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (result Hv) "[%Hr $]".
    by subst result.
  Qed.
End Storage.
