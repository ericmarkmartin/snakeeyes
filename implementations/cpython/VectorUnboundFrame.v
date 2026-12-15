From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack VectorCount.
From SnakeEyes.CPython Require Import RichSlotCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition method_vector (stack : loc) (unbound : bool) :=
  if unbound then stack else stack offset{void*}ₗ 1.

Definition method_count n (unbound : bool) :=
  if unbound then encode_count n false else encode_count (n - 1) true.

Lemma method_count_view n unbound :
  0 < n ≤ max_int ssize_t ->
  nargs (method_count n unbound) = (if unbound then n else n - 1) ∧
  saved_slot (method_count n unbound) = negb unbound.
Proof.
  intros Hn. change (0 < n ≤ offset_bit - 1) in Hn.
  destruct unbound; apply count_inverse; lia.
Qed.

Definition call_unbound (api t : loc) (flag : val) (fn stack : loc) (n : val) :=
  Call (Val api) [Val t; Val flag; Val fn; Val stack; Val n].

Definition call_vector_tstate (api t fn stack : loc) (v : val) :=
  Call (Val api) [Val t; Val fn; Val stack; Val v; Val NULL_loc].

Record vector_frame := VectorFrame {
  vf_thread : loc;
  vf_unbound : loc;
  vf_func : loc;
  vf_args : loc;
  vf_n : loc;
  vf_raw : loc
}.

Definition vf_layout f :=
  has_layout_loc (vf_thread f) void* /\ has_layout_loc (vf_unbound f) (it_layout i32) /\
  has_layout_loc (vf_func f) void* /\ has_layout_loc (vf_args f) void* /\
  has_layout_loc (vf_n f) (it_layout i64) /\ has_layout_loc (vf_raw f) (it_layout u64).

Definition vf_blocks vector f :=
  subst_stmt [("tstate", val_of_loc (vf_thread f)); ("unbound", val_of_loc (vf_unbound f));
    ("func", val_of_loc (vf_func f)); ("args", val_of_loc (vf_args f));
    ("nargs", val_of_loc (vf_n f)); ("nargsf", val_of_loc (vf_raw f))]
    <$> f_code (impl_vectorcall_unbound vector).

Ltac vector_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition vf_stack f : iProp Σ :=
    (vf_thread f ↦|void*| ∗ vf_unbound f ↦|it_layout i32| ∗ vf_func f ↦|void*| ∗
      vf_args f ↦|void*| ∗ vf_n f ↦|it_layout i64| ∗ vf_raw f ↦|it_layout u64|)%I.

  Definition vf_post f (Φ : val -> iProp Σ) v : iProp Σ := (vf_stack f ∗ Φ v)%I.

  Lemma wp_vector_frame api vector t flag fn args count unbound n (Φ : val -> iProp Σ) :
    val_to_Z flag i32 = Some (bool_to_Z unbound) -> val_to_Z count i64 = Some n ->
    fntbl_entry api (impl_vectorcall_unbound vector) -∗
    (∀ f, ⌜vf_layout f⌝ -∗ vf_thread f ↦ val_of_loc t -∗ vf_unbound f ↦ flag -∗
       vf_func f ↦ val_of_loc fn -∗ vf_args f ↦ val_of_loc args -∗ vf_n f ↦ count -∗
       vf_raw f ↦|it_layout u64| -∗ WPs Goto "#0" {{ vf_blocks vector f, vf_post f Φ }}) -∗
    WP call_unbound api t flag fn args count {{ Φ }}.
  Proof.
    iIntros (Hflag Hn) "Hfn Hbody".
    iApply (wp_call (val_of_loc api)
      [val_of_loc t; flag; val_of_loc fn; val_of_loc args; count] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; first exact (val_to_Z_length _ _ _ Hflag).
      do 2 (constructor; first apply val_of_loc_n_length).
      constructor; [exact (val_to_Z_length _ _ _ Hn)|constructor].
    - iNext. iIntros (params locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? ax ? Ha Hax]; subst.
      inversion Hax as [|b ? bx ? Hb Hbx]; subst.
      inversion Hbx as [|c ? cx ? Hc Hcx]; subst.
      inversion Hcx as [|d ? dx ? Hd Hdx]; subst.
      inversion Hdx as [|e ? ex ? He Hex]; subst. inversion Hex; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|raw [|? ?]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & Hc & Hd & He & _)".
      iDestruct "Hlocals" as "[Hr _]".
      iDestruct (heap_mapsto_layout_has_layout with "Hr") as %Hr.
      set f := VectorFrame a b c d e raw.
      iExists (vf_post f Φ). iSplitL.
      + iApply ("Hbody" $! f with "[] Ha Hb Hc Hd He Hr"). iPureIntro. by repeat split.
      + iIntros (v) "[(Ha & Hb & Hc & Hd & He & Hr) Hpost]". simpl. by iFrame.
  Qed.
End Frame.
