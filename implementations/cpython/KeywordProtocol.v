From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Ternary VectorCount.
From SnakeEyes.CPython Require Import VectorDictFrame VectorDispatchFrame CheckCallFrame
  KeywordCount KeywordFrame.

Local Open Scope string_scope.

Definition kw_unpack_call dict (t args : loc) (v : val) (k slot : loc) :=
  Call (Val (vk_unpack dict)) [Val t; Val args; Val v; Val k; Val slot].

Definition kw_invoke_expr r :=
  Call (use{PtrOp} (Val (kr_function r)))%E [(use{PtrOp} (Val (kr_callable r)))%E;
    (use{PtrOp} (Val (kr_values r)))%E; kw_flagged (kr_count r);
    (use{PtrOp} (Val (kr_names r)))%E].

Definition kw_free_expr dict r :=
  Call (Val (vk_free dict)) [(use{PtrOp} (Val (kr_values r)))%E;
    (use{IntOp i64} (Val (kr_count r)))%E; (use{PtrOp} (Val (kr_names r)))%E].

Definition kw_check_expr (check : loc) r :=
  Call (Val check) [(use{PtrOp} (Val (kr_thread r)))%E;
    (use{PtrOp} (Val (kr_callable r)))%E; (use{PtrOp} (Val (kr_result r)))%E;
    Val NULL_loc].

Section Protocol.
  Context `{!refinedcG Σ}.
  Variable dict : dict_symbols.
  Variable check : loc.

  (* The result may be a NULL pointer in either byte representation.
     It is kept across cleanup, which may run arbitrary Python code. *)
  Definition kw_invoke t fn p array names v n (Φ : val -> iProp Σ) :=
    (∀ u, ⌜val_to_Z u u64 = Some (encode_count n true)⌝ -∗
      WP vector_public fn p array u names {{ result,
        ⌜is_Some (val_to_loc result)⌝ ∗
        WP call_three (vk_free dict) array v names {{ _,
          WP check_call check t p result NULL_loc {{ Φ }} }} }})%I.

  (* A failed unpack has no caller cleanup, even if the helper itself
     released a partially built names tuple. Only success grants the
     names pointer and the temporary values array. *)
  Definition kw_loaded t fn p slot v n (Φ : val -> iProp Σ) ret :=
    ((⌜ret = val_of_loc NULL_loc⌝ ∗ slot ↦|void*| ∗ Φ (val_of_loc NULL_loc)) ∨
     (∃ array names, ⌜ret = val_of_loc array⌝ ∗ loc_in_bounds array 0 ∗
       slot ↦ val_of_loc names ∗ kw_invoke t fn p array names v n Φ))%I.

  Definition kw_unpack t fn p args k v n (Φ : val -> iProp Σ) :=
    (∀ slot, ⌜has_layout_loc slot void*⌝ -∗ slot ↦|void*| -∗
      WP kw_unpack_call dict t args v k slot {{ kw_loaded t fn p slot v n Φ }})%I.
End Protocol.
