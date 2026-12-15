From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import VectorCallCode VectorFields.

Local Open Scope string_scope.

Definition vector_invoke (api t p args : loc) (raw : val) (names : loc) :=
  Call (Val api) [Val t; Val p; Val args; Val raw; Val names].

Definition vector_public (api p args : loc) (raw : val) (names : loc) :=
  Call (Val api) [Val p; Val args; Val raw; Val names].

Record vector_args_frame := VectorArgsFrame {
  va_obj : loc;
  va_array : loc;
  va_count : loc;
  va_names : loc
}.

Definition va_layout f :=
  has_layout_loc (va_obj f) void* /\ has_layout_loc (va_array f) void* /\
  has_layout_loc (va_count f) (it_layout u64) /\ has_layout_loc (va_names f) void*.

Definition va_vars f name :=
  [(name, val_of_loc (va_obj f)); ("args", val_of_loc (va_array f));
   ("nargsf", val_of_loc (va_count f)); ("kwnames", val_of_loc (va_names f))].

Record vector_dispatch_frame := VectorDispatchFrame {
  vd_thread : loc;
  vd_args : vector_args_frame;
  vd_res : loc;
  vd_size : loc;
  vd_target : loc
}.

Definition vd_layout f :=
  has_layout_loc (vd_thread f) void* /\ va_layout (vd_args f) /\
  has_layout_loc (vd_res f) void* /\ has_layout_loc (vd_size f) (it_layout i64) /\
  has_layout_loc (vd_target f) void*.

Definition vd_blocks env f :=
  subst_stmt (("tstate", val_of_loc (vd_thread f)) :: va_vars (vd_args f) "callable" ++
    [("res", val_of_loc (vd_res f)); ("nargs", val_of_loc (vd_size f));
     ("func", val_of_loc (vd_target f))]) <$> f_code (vector_dispatch_body env).

Ltac vd_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition va_args f p args v names : iProp Σ :=
    (va_obj f ↦ val_of_loc p ∗ va_array f ↦ val_of_loc args ∗ va_count f ↦ v ∗
      va_names f ↦ val_of_loc names)%I.

  Definition va_space f : iProp Σ :=
    (va_obj f ↦|void*| ∗ va_array f ↦|void*| ∗ va_count f ↦|it_layout u64| ∗
      va_names f ↦|void*|)%I.

  Lemma va_forget f p args v raw names :
    va_layout f -> val_to_Z v u64 = Some raw -> va_args f p args v names -∗ va_space f.
  Proof.
    iIntros ((Hp & Ha & Hn & Hk) Hv) "(Hp & Ha & Hn & Hk)".
    iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_int _ _ _ _ Hn Hv with "Hn") as "Hn".
    iPoseProof (forget_pointer _ _ Hk with "Hk") as "Hk". by iFrame.
  Qed.

  Definition vd_locals f : iProp Σ :=
    (vd_res f ↦|void*| ∗ vd_size f ↦|it_layout i64| ∗ vd_target f ↦|void*|)%I.

  Definition vd_post f (Φ : val -> iProp Σ) r : iProp Σ :=
    (vd_thread f ↦|void*| ∗ va_space (vd_args f) ∗ vd_locals f ∗ Φ r)%I.

  Lemma wp_vd_frame env t p args v raw names (Φ : val -> iProp Σ) :
    val_to_Z v u64 = Some raw ->
    fntbl_entry (vc_dispatch env) (vector_dispatch_body env) -∗
    (∀ f, ⌜vd_layout f⌝ -∗ vd_thread f ↦ val_of_loc t -∗
      va_args (vd_args f) p args v names -∗ vd_locals f -∗
      WPs Goto "#0" {{ vd_blocks env f, vd_post f Φ }}) -∗
    WP vector_invoke (vc_dispatch env) t p args v names {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hbody".
    iApply (wp_call (val_of_loc (vc_dispatch env))
      [val_of_loc t; val_of_loc p; val_of_loc args; v; val_of_loc names] with "Hfn").
    - apply val_to_of_loc.
    - do 3 (constructor; first apply val_of_loc_n_length).
      constructor; first exact (val_to_Z_length _ _ _ Hv).
      constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (params locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? ax ? Ha Hax]; subst.
      inversion Hax as [|b ? bx ? Hb Hbx]; subst.
      inversion Hbx as [|c ? cx ? Hc Hcx]; subst.
      inversion Hcx as [|d ? dx ? Hd Hdx]; subst.
      inversion Hdx as [|e ? ex ? He Hex]; subst. inversion Hex; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|res [|n [|fn [|? ?]]]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & Hc & Hd & He & _)".
      iDestruct "Hlocals" as "(Hr & Hn & Hf & _)".
      iDestruct (heap_mapsto_layout_has_layout with "Hr") as %Hr.
      iDestruct (heap_mapsto_layout_has_layout with "Hn") as %Hn.
      iDestruct (heap_mapsto_layout_has_layout with "Hf") as %Hf.
      set f := VectorDispatchFrame a (VectorArgsFrame b c d e) res n fn.
      iExists (vd_post f Φ). iSplitL.
      + iApply ("Hbody" $! f with "[] Ha [$Hb $Hc $Hd $He] [$Hr $Hn $Hf]").
        iPureIntro. by repeat split.
      + iIntros (r) "(Ha & (Hb & Hc & Hd & He) & (Hr & Hn & Hf) & Hpost)". simpl. by iFrame.
  Qed.
End Frame.
