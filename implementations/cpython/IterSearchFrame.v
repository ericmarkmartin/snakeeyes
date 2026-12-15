From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Search.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import SearchFrame IterSearchCode.

Local Open Scope string_scope.

(* The two bodies differ solely at the increment of a missed index.
   The signed version can still be used for both other operations. *)
Inductive index_increment := SignedIncrement | UnsignedIncrement.

Definition search_supported mode op :=
  match mode with SignedIncrement => op <> FirstIndex | UnsignedIncrement => True end.

Record scan_symbols := {
  sc_overflow : loc;
  sc_type_error : loc;
  sc_value_error : loc;
  sc_count_message : loc;
  sc_missing_message : loc;
  sc_index_message : loc;
  sc_type_message : loc;
  sc_matches : loc;
  sc_occurred : loc;
  sc_set_string : loc;
  sc_next : loc;
  sc_get_iter : loc;
  sc_compare : loc;
  sc_decref : loc;
  sc_unreachable : loc;
  sc_null_error : loc;
  sc_diagnose : loc
}.

Definition scan_body env mode :=
  (match mode with
   | SignedIncrement => impl__PySequence_IterSearch
   | UnsignedIncrement => impl_snakeeyes_iter_search
   end)
    (sc_overflow env) (sc_type_error env) (sc_value_error env)
    (sc_count_message env) (sc_missing_message env) (sc_index_message env)
    (sc_type_message env) (sc_matches env) (sc_occurred env) (sc_set_string env)
    (sc_next env) (sc_get_iter env) (sc_compare env) (sc_decref env)
    (sc_unreachable env) (sc_null_error env) (sc_diagnose env).

Record scan_frame := ScanFrame {
  sc_seq : loc;
  sc_obj : loc;
  sc_op : loc;
  sc_item : loc;
  sc_wrapped : loc;
  sc_it : loc;
  sc_n : loc;
  sc_cmp : loc
}.

Definition scan_layout f :=
  has_layout_loc (sc_seq f) void* /\ has_layout_loc (sc_obj f) void* /\
  has_layout_loc (sc_op f) (it_layout i32) /\ has_layout_loc (sc_item f) void* /\
  has_layout_loc (sc_wrapped f) (it_layout i32) /\ has_layout_loc (sc_it f) void* /\
  has_layout_loc (sc_n f) (it_layout i64) /\ has_layout_loc (sc_cmp f) (it_layout i32).

Definition scan_fn_blocks fn f :=
  subst_stmt [("seq", val_of_loc (sc_seq f)); ("obj", val_of_loc (sc_obj f));
              ("operation", val_of_loc (sc_op f)); ("item", val_of_loc (sc_item f));
              ("wrapped", val_of_loc (sc_wrapped f)); ("it", val_of_loc (sc_it f));
              ("n", val_of_loc (sc_n f)); ("cmp", val_of_loc (sc_cmp f))] <$> f_code fn.

Definition scan_blocks env mode := scan_fn_blocks (scan_body env mode).

Ltac scan_jump mode :=
  iApply wps_goto; [destruct mode; reflexivity|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Lemma search_opcode_bytes op : val_to_Z (i2v (search_opcode op) i32) i32 = Some (search_opcode op).
Proof. by destruct op. Qed.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition scan_locals f : iProp Σ :=
    (sc_item f ↦|void*| ∗ sc_wrapped f ↦|it_layout i32| ∗ sc_it f ↦|void*| ∗
     sc_n f ↦|it_layout i64| ∗ sc_cmp f ↦|it_layout i32|)%I.

  Definition scan_stack f : iProp Σ :=
    (sc_seq f ↦|void*| ∗ sc_obj f ↦|void*| ∗ sc_op f ↦|it_layout i32| ∗ scan_locals f)%I.

  Definition scan_post f (Φ : val -> iProp Σ) r : iProp Σ :=
    (scan_stack f ∗ Φ r)%I.

  Lemma wp_scan_frame fn api p q op (Φ : val -> iProp Σ) :
    f_args fn = [("seq", void*); ("obj", void*); ("operation", it_layout i32)] ->
    f_local_vars fn =
      [("item", void*); ("wrapped", it_layout i32); ("it", void*);
       ("n", it_layout i64); ("cmp", it_layout i32)] ->
    f_init fn = "#0" ->
    fntbl_entry api fn -∗
    (∀ f, ⌜scan_layout f⌝ -∗ sc_seq f ↦ val_of_loc p -∗ sc_obj f ↦ val_of_loc q -∗
      sc_op f ↦ i2v (search_opcode op) i32 -∗ scan_locals f -∗
      WPs Goto "#0" {{ scan_fn_blocks fn f, scan_post f Φ }}) -∗
    WP call_iter_search api p q op {{ Φ }}.
  Proof.
    iIntros (Hargs Hlocals Hinit) "Hfn Hbody".
    iApply (wp_call (val_of_loc api)
      [val_of_loc p; val_of_loc q; i2v (search_opcode op) i32] with "Hfn").
    - apply val_to_of_loc.
    - rewrite Hargs. do 2 (constructor; first apply val_of_loc_n_length).
      constructor; [exact (val_to_Z_length _ _ _ (search_opcode_bytes op))|constructor].
    - rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? ax ? Ha Hax]; subst.
      inversion Hax as [|b ? bx ? Hb Hbx]; subst.
      inversion Hbx as [|c ? cx ? Hc Hcx]; subst. inversion Hcx; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|item [|wrap [|it [|n [|cmp [|? ?]]]]]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)".
      iDestruct "Hlocals" as "(Hitem & Hwrap & Hit & Hn & Hcmp & _)".
      iDestruct (heap_mapsto_layout_has_layout with "Hitem") as %Hitem.
      iDestruct (heap_mapsto_layout_has_layout with "Hwrap") as %Hwrap.
      iDestruct (heap_mapsto_layout_has_layout with "Hit") as %Hit.
      iDestruct (heap_mapsto_layout_has_layout with "Hn") as %Hn.
      iDestruct (heap_mapsto_layout_has_layout with "Hcmp") as %Hcmp.
      set f := ScanFrame a b c item wrap it n cmp.
      iExists (scan_post f Φ). iSplitL.
      + iApply ("Hbody" $! f with "[] Ha Hb Hc [$Hitem $Hwrap $Hit $Hn $Hcmp]").
        iPureIntro. by repeat split.
      + iIntros (r) "[(Ha & Hb & Hc & Hitem & Hwrap & Hit & Hn & Hcmp) Hpost]".
        simpl. by iFrame.
  Qed.
End Frame.
