From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import Fields HashFailure HashDispatch HashSlotCode
  IndexError MethodCall.

Local Open Scope string_scope.

Record hash_symbols := HashSymbols {
  hs_dispatch : hash_env;
  hs_diagnostic : hash_error;
  hs_integer : loc;
  hs_runtime : loc;
  hs_none : loc;
  hs_message : loc;
  hs_clear : loc;
  hs_occurred : loc;
  hs_set_string : loc;
  hs_as_ssize : loc;
  hs_feature : loc;
  hs_decref : loc;
  hs_calls : method_calls;
  hs_lookup : loc
}.

Definition hash_slot_body env :=
  impl_slot_tp_hash (hash_type_error (hs_diagnostic env)) (hs_integer env)
    (hs_runtime env) (hs_none env) (hs_message env) (hs_clear env) (hs_occurred env)
    (hs_set_string env) (hs_as_ssize env) (hash_missing (hs_dispatch env)) (hs_feature env)
    (hs_decref env) (hash_get_type (hs_dispatch env)) (method_call (hs_calls env)) (hs_lookup env).

Definition hash_name_expr (r : loc) :=
  (((((((Val r at{struct_runtime} "static_objects")
    at{struct_statics} "singletons") at{struct_singletons} "strings")
    at{struct_strings} "identifiers") at{struct_identifiers} "_py___hash__")
    at{struct_hash_name} "_ascii") at{struct_literal_ascii} "ob_base")%E.

Definition hash_name_addr (r : loc) :=
  ((((((r at{struct_runtime}ₗ "static_objects")
    at{struct_statics}ₗ "singletons") at{struct_singletons}ₗ "strings")
    at{struct_strings}ₗ "identifiers") at{struct_identifiers}ₗ "_py___hash__")
    at{struct_hash_name}ₗ "_ascii") at{struct_literal_ascii}ₗ "ob_base".

Record hash_frame := HashFrame {
  hs_self : loc;
  hs_result : loc;
  hs_func : loc;
  hs_old : loc;
  hs_unbound : loc;
  hs_dst : loc;
  hs_value : loc
}.

Definition slot_blocks env f :=
  subst_stmt [("self", val_of_loc (hs_self f)); ("res", val_of_loc (hs_result f));
    ("func", val_of_loc (hs_func f)); ("_tmp_old_dst", val_of_loc (hs_old f));
    ("unbound", val_of_loc (hs_unbound f)); ("_tmp_dst_ptr", val_of_loc (hs_dst f));
    ("h", val_of_loc (hs_value f))] <$> f_code (hash_slot_body env).

Ltac hash_slot_jump :=
  iApply wps_goto; [reflexivity|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Lemma read_hash_name r :
    loc_in_bounds r (ly_size struct_runtime) -∗
    subobject (hash_name_expr r) (hash_name_addr r) struct__object.
  Proof.
    iIntros "#Hr". rewrite /hash_name_expr /hash_name_addr.
    do 7 (iApply read_subobject; first by eexists).
    iIntros "!>" (Φ) "HΦ". iApply @wp_value. by iApply "HΦ".
  Qed.

  Definition slot_scratch f : iProp Σ :=
    (hs_old f ↦|void*| ∗ hs_unbound f ↦|it_layout i32| ∗ hs_dst f ↦|void*|)%I.

  Definition slot_idle f : iProp Σ :=
    (hs_self f ↦|void*| ∗ hs_func f ↦|void*| ∗ slot_scratch f)%I.

  Definition slot_post f (Φ : val -> iProp Σ) v : iProp Σ :=
    (slot_idle f ∗ hs_result f ↦|void*| ∗ hs_value f ↦|it_layout ssize_t| ∗ Φ v)%I.

  Lemma wp_hash_frame env api p (Φ : val -> iProp Σ) :
    fntbl_entry api (hash_slot_body env) -∗
    (∀ f, ⌜has_layout_loc (hs_self f) void*⌝ -∗ hs_self f ↦ val_of_loc p -∗
      hs_func f ↦|void*| -∗ slot_scratch f -∗ hs_result f ↦|void*| -∗
      hs_value f ↦|it_layout ssize_t| -∗
      WPs Goto "#0" {{ slot_blocks env f, slot_post f Φ }}) -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros "Hapi Hbody". iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hapi").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? xs ? Ha Hxs]; subst. inversion Hxs; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|r [|b [|o [|u [|d [|h [|? ?]]]]]]]; try discriminate.
      iDestruct "Hargs" as "[Ha _]".
      iDestruct "Hlocals" as "(Hr & Hb & Ho & Hu & Hd & Hh & _)".
      iExists (slot_post (HashFrame a r b o u d h) Φ). iSplitL.
      + by iApply ("Hbody" $! (HashFrame a r b o u d h) with "[] Ha Hb [$Ho $Hu $Hd] Hr Hh").
      + iIntros (v) "((Ha & Hb & Ho & Hu & Hd) & Hr & Hh & Hpost)". simpl. by iFrame.
  Qed.
End Frame.
