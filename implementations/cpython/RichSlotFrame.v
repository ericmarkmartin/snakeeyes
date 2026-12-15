From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Calls.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import RichSlotCode.

Local Open Scope string_scope.

Record rich_slot_symbols := {
  rs_declined : loc;
  rs_names : loc;
  rs_clear : loc;
  rs_drop : loc;
  rs_get : loc;
  rs_lookup : loc;
  rs_unbound : loc
}.

Definition rich_slot_body env :=
  impl_slot_tp_richcompare (rs_declined env) (rs_names env) (rs_clear env)
    (rs_drop env) (rs_get env) (rs_lookup env) (rs_unbound env).

Record rich_slot_frame := RichSlotFrame {
  rs_self : loc;
  rs_other : loc;
  rs_op : loc;
  rs_res : loc;
  rs_fun : loc;
  rs_thread : loc;
  rs_flag : loc;
  rs_stack : loc
}.

Definition rs_layout f :=
  has_layout_loc (rs_self f) void* /\ has_layout_loc (rs_other f) void* /\
  has_layout_loc (rs_op f) (it_layout i32) /\ has_layout_loc (rs_res f) void* /\
  has_layout_loc (rs_fun f) void* /\ has_layout_loc (rs_thread f) void* /\
  has_layout_loc (rs_flag f) (it_layout i32) /\ has_layout_loc (rs_stack f) (mk_array_layout void* 2).

Definition rs_blocks env f :=
  subst_stmt [("self", val_of_loc (rs_self f)); ("other", val_of_loc (rs_other f));
    ("op", val_of_loc (rs_op f)); ("res", val_of_loc (rs_res f));
    ("func", val_of_loc (rs_fun f)); ("tstate", val_of_loc (rs_thread f));
    ("unbound", val_of_loc (rs_flag f)); ("stack", val_of_loc (rs_stack f))]
    <$> f_code (rich_slot_body env).

Ltac rich_slot_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition rs_locals f : iProp Σ :=
    (rs_res f ↦|void*| ∗ rs_fun f ↦|void*| ∗ rs_thread f ↦|void*| ∗
      rs_flag f ↦|it_layout i32| ∗ rs_stack f ↦|mk_array_layout void* 2|)%I.

  Definition rs_post f (Φ : val -> iProp Σ) v : iProp Σ :=
    (rs_self f ↦|void*| ∗ rs_other f ↦|void*| ∗ rs_op f ↦|it_layout i32| ∗ rs_locals f ∗ Φ v)%I.

  Lemma wp_rich_slot_frame api env p q i op (Φ : val -> iProp Σ) :
    val_to_Z i i32 = Some (comparison_code op) ->
    fntbl_entry api (rich_slot_body env) -∗
    (∀ f, ⌜rs_layout f⌝ -∗ rs_self f ↦ val_of_loc p -∗ rs_other f ↦ val_of_loc q -∗
      rs_op f ↦ i -∗ rs_locals f -∗ WPs Goto "#0" {{ rs_blocks env f, rs_post f Φ }}) -∗
    WP Call (Val api) [Val p; Val q; Val i] {{ Φ }}.
  Proof.
    iIntros (Hi) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p; val_of_loc q; i] with "Hfn").
    - apply val_to_of_loc.
    - do 2 (constructor; first apply val_of_loc_n_length).
      constructor; [exact (val_to_Z_length _ _ _ Hi)|constructor].
    - iNext. iIntros (params locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? ax ? Ha Hax]; subst.
      inversion Hax as [|b ? bx ? Hb Hbx]; subst.
      inversion Hbx as [|c ? cx ? Hc Hcx]; subst. inversion Hcx; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|res [|fn [|t [|u [|stack [|? ?]]]]]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)".
      iDestruct "Hlocals" as "(Hr & Hfn & Ht & Hu & Hstack & _)".
      iDestruct (heap_mapsto_layout_has_layout with "Hr") as %Hr.
      iDestruct (heap_mapsto_layout_has_layout with "Hfn") as %Hfn.
      iDestruct (heap_mapsto_layout_has_layout with "Ht") as %Ht.
      iDestruct (heap_mapsto_layout_has_layout with "Hu") as %Hu.
      iDestruct (heap_mapsto_layout_has_layout with "Hstack") as %Hstack.
      set f := RichSlotFrame a b c res fn t u stack.
      iExists (rs_post f Φ). iSplitL.
      + iApply ("Hbody" $! f with "[] Ha Hb Hc [$Hr $Hfn $Ht $Hu $Hstack]").
        iPureIntro. by repeat split.
      + iIntros (v) "(Ha & Hb & Hc & (Hr & Hfn & Ht & Hu & Hstack) & Hpost)". simpl. by iFrame.
  Qed.
End Frame.
