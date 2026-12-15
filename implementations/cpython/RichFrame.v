From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Calls.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import RichDispatchCode.

Local Open Scope string_scope.

Record rich_symbols := {
  rd_type_error : loc;
  rd_false : loc;
  rd_declined : loc;
  rd_swaps : loc;
  rd_true : loc;
  rd_format : loc;
  rd_names : loc;
  rd_subtype : loc;
  rd_drop : loc;
  rd_exact : loc;
  rd_type : loc;
  rd_retain : loc;
  rd_report : loc
}.

Definition rich_body env :=
  impl_do_richcompare (rd_type_error env) (rd_false env) (rd_declined env)
    (rd_swaps env) (rd_true env) (rd_format env) (rd_names env) (rd_subtype env)
    (rd_drop env) (rd_exact env) (rd_type env) (rd_retain env) (rd_report env).

Record rich_frame := RichFrame {
  rd_thread : loc;
  rd_left : loc;
  rd_right : loc;
  rd_op : loc;
  rd_res : loc;
  rd_checked : loc;
  rd_func : loc
}.

Definition rd_layout f :=
  has_layout_loc (rd_thread f) void* /\ has_layout_loc (rd_left f) void* /\
  has_layout_loc (rd_right f) void* /\ has_layout_loc (rd_op f) (it_layout i32) /\
  has_layout_loc (rd_res f) void* /\ has_layout_loc (rd_checked f) (it_layout i32) /\
  has_layout_loc (rd_func f) void*.

Definition rd_blocks env f :=
  subst_stmt [("tstate", val_of_loc (rd_thread f)); ("v", val_of_loc (rd_left f));
    ("w", val_of_loc (rd_right f)); ("op", val_of_loc (rd_op f));
    ("res", val_of_loc (rd_res f)); ("checked_reverse_op", val_of_loc (rd_checked f));
    ("f", val_of_loc (rd_func f))] <$> f_code (rich_body env).

Ltac rich_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

(* Three call sites share slot loading, callback and decline handling.
   The two reverse calls read the swapped opcode from the same array. *)
Inductive rich_site := FirstReverse | Forward | LastReverse.
Definition rd_label s (a b c : label) :=
  match s with FirstReverse => a | Forward => b | LastReverse => c end.
Definition rd_load s := rd_label s "#22" "#1" "#10".
Definition rd_hit s := rd_label s "#23" "#17" "#11".
Definition rd_miss s := rd_label s "#27" "#21" "#15".
Definition rd_release s := rd_label s "#24" "#18" "#12".
Definition rd_return s := rd_label s "#25" "#19" "#13".
Definition rd_decline s := rd_label s "#26" "#20" "#14".
Definition rd_next s := rd_label s "#1" "#2" "#3".
Definition rd_reverse s := if s is Forward then false else true.
Definition rd_seen s was := if s is FirstReverse then true else was.

Definition rd_word b := i2v (bool_to_Z b) i32.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition rd_args f t p q i : iProp Σ :=
    (rd_thread f ↦ val_of_loc t ∗ rd_left f ↦ val_of_loc p ∗
      rd_right f ↦ val_of_loc q ∗ rd_op f ↦ i)%I.

  Definition rd_idle f t p q i seen : iProp Σ :=
    (rd_args f t p q i ∗ rd_res f ↦|void*| ∗
      rd_checked f ↦ rd_word seen ∗ rd_func f ↦|void*|)%I.

  Definition rd_stack f : iProp Σ :=
    (rd_thread f ↦|void*| ∗ rd_left f ↦|void*| ∗ rd_right f ↦|void*| ∗
      rd_op f ↦|it_layout i32| ∗ rd_res f ↦|void*| ∗
      rd_checked f ↦|it_layout i32| ∗ rd_func f ↦|void*|)%I.

  Definition rd_post f (Φ : val -> iProp Σ) v : iProp Σ :=
    (rd_stack f ∗ Φ v)%I.

  Lemma rd_close f t p q i op seen :
    rd_layout f -> val_to_Z i i32 = Some (comparison_code op) ->
    rd_idle f t p q i seen -∗ rd_stack f.
  Proof.
    iIntros ((Ht & Ha & Hb & Hi & _ & Hc & _) Hv)
      "((Ht & Ha & Hb & Hi) & Hr & Hc & Hf)".
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iPoseProof (forget_int _ _ _ _ Hi Hv with "Hi") as "Hi".
    iPoseProof (forget_int _ _ _ _ Hc (i2v_bool_Some seen i32) with "Hc") as "Hc".
    by iFrame.
  Qed.

  Lemma wp_rich_frame env api t p q i op (Φ : val -> iProp Σ) :
    val_to_Z i i32 = Some (comparison_code op) ->
    fntbl_entry api (rich_body env) -∗
    (∀ f, ⌜rd_layout f⌝ -∗ rd_args f t p q i -∗ rd_res f ↦|void*| -∗
      rd_checked f ↦|it_layout i32| -∗ rd_func f ↦|void*| -∗
      WPs Goto "#0" {{ rd_blocks env f, rd_post f Φ }}) -∗
    WP Call (Val api) [Val t; Val p; Val q; Val i] {{ Φ }}.
  Proof.
    iIntros (Hi) "Hfn Hbody".
    iApply (wp_call (val_of_loc api)
      [val_of_loc t; val_of_loc p; val_of_loc q; i] with "Hfn").
    - apply val_to_of_loc.
    - do 3 (constructor; first apply val_of_loc_n_length).
      constructor; [exact (val_to_Z_length _ _ _ Hi)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|s ? sx ? Hs Hsx]; subst.
      inversion Hsx as [|a ? ax ? Ha Hax]; subst.
      inversion Hax as [|b ? bx ? Hb Hbx]; subst.
      inversion Hbx as [|c ? cx ? Hc Hcx]; subst. inversion Hcx; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|res [|check [|fn [|? ?]]]]; try discriminate.
      iDestruct "Hargs" as "(Hs & Ha & Hb & Hc & _)".
      iDestruct "Hlocals" as "(Hr & Hcheck & Hfn & _)".
      iDestruct (heap_mapsto_layout_has_layout with "Hr") as %Hr.
      iDestruct (heap_mapsto_layout_has_layout with "Hcheck") as %Hcheck.
      iDestruct (heap_mapsto_layout_has_layout with "Hfn") as %Hfn.
      set f := RichFrame s a b c res check fn.
      iExists (rd_post f Φ). iSplitL.
      + iApply ("Hbody" $! f with "[] [$Hs $Ha $Hb $Hc] Hr Hcheck Hfn").
        iPureIntro. by repeat split.
      + iIntros (v) "[(Hs & Ha & Hb & Hc & Hr & Hcheck & Hfn) Hpost]". simpl. by iFrame.
  Qed.
End Frame.
