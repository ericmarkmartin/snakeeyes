From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Scope Analysis Infer ReturnObject ReturnResources ReturnTyping ReturnCalls FrameAnalysis FrameFacts
  Items Refinement AbstractCalls Unreachable ObjectAnalysis.
From Stdlib Require Import Bool PeanoNat.

Section Soundness.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable family : array_kind.
  Local Notation model := (sequence_model limit fault).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation post := (object_facts fault γ η).
  Local Notation check Γ body r := (object_typed model γ δ objects aux Γ [] body (post r)).
  Local Notation row items info := (initial γ η x header family items (known_slot info)).
  Local Notation context ys items info := (receiver_env ys (row items info)).
  Implicit Types (Γ : environment Σ (sequence_state Id) Id) (y : Id)
    (info : facts) (r : object_report) (ys items : list Id).

  (* The unknown locals include detached items. A known mark is the
     only way to reuse the receiver's permission through one of them. *)
  Theorem infer_objects_sound body ys items info rows flags r :
    marks x (ys ++ [x]) flags -> item_marks x items rows ->
    predicts_count items (stored_count info) ->
    check_scope (length flags) 0 body = true ->
    infer_objects mode family info rows flags body = Some r ->
    check (context ys items info) body r.
  Proof.
    induction body as [i next IH|f i next IH|i|z|i next IH|i yes IHyes no IHno|
      i|i n next IH|f i yes IHyes no IHno|i] in ys, items, info, rows, flags, r |- *;
      intros Hmarks Hrows Hcount Hscope Hresult; simpl in Hscope, Hresult;
      rewrite ?andb_true_iff ?Nat.ltb_lt in Hscope; try discriminate.
    - destruct Hscope as [Hi Hnext]. destruct (flags !! i) as [b|] eqn:Hb; last discriminate.
      destruct (marked_lookup _ _ _ _ _ Hmarks Hb) as (y & Hy & Heq).
      eapply return_copy with (x := y); first by rewrite receiver_names.
      apply (IH (y::ys) items info rows (b::flags) r); [by constructor|done|done|done|done].
    - destruct Hscope as [Hi Hnext]. destruct (lookup_lt_is_Some_2 flags i Hi) as [b Hb].
      destruct (marked_lookup _ _ _ _ _ Hmarks Hb) as (y & Hy & Heq).
      destruct f as [f|].
      + destruct (always_aborts f) eqn:Hstop.
        { destruct f; try discriminate. injection Hresult as <-.
          eapply object_abort with (y := y); first by rewrite receiver_names.
          rewrite receiver_names. have Hlen := Forall2_length _ _ _ Hmarks. by rewrite -Hlen in Hnext. }
        destruct (passive f) eqn:Hpass.
        { eapply return_call with (x := y) (Δ := context ys items info);
            [by rewrite receiver_names|done| |by eapply IH].
          intros token. by apply passive_operation. }
        destruct (allowed family f) eqn:Hallow; last discriminate.
        rewrite Hb in Hresult. destruct b; last discriminate.
        destruct (infer_objects _ _ _ _ _ _) as [a|] eqn:Hrec in Hresult; last discriminate.
        injection Hresult as <-. apply (abstract_invoke mode); [ |done|].
        * rewrite receiver_names. by rewrite (Heq eq_refl) in Hy.
        * eapply IH; [exact Hmarks|by apply marks_after|by apply update_count|done|exact Hrec].
      + destruct next; try discriminate. destruct value; try discriminate.
        rewrite Hb in Hresult. injection Hresult as <-.
        eapply publish_local with (y := y); [by rewrite receiver_names|done|done].
    - destruct Hscope as [_ Hnext].
      destruct (flags !! i) as [[|]|] eqn:Hb; try discriminate.
      have Hi := marked_receiver _ _ _ _ Hmarks Hb.
      destruct rows as [bits|]; rewrite /read_summary in Hresult.
      + have Hread := index_marks _ _ _ n Hrows.
        destruct (at_index bits n) as [b|] eqn:Hat.
        * destruct Hread as (y & Hy & Heq).
          eapply abstract_read; [by rewrite receiver_names|congruence|].
          intros z Hz. rewrite Hy in Hz. injection Hz as <-.
          apply (IH (y::ys) items info (Some bits) (b::flags) r);
            [by constructor|done|done|done|done].
        * injection Hresult as <-.
          eapply abstract_read; [by rewrite receiver_names|done|congruence].
      + destruct (infer_objects _ _ _ _ _ _) as [a|] eqn:Hrec in Hresult; last discriminate.
        injection Hresult as <-. eapply abstract_read; [by rewrite receiver_names|done|].
        intros y _. apply add_object_error. apply (IH (y::ys) items info None (false::flags) a);
          [by constructor|done|done|done|done].
  Qed.

  Corollary analyze_objects_sound items info rows body r :
    item_marks x items rows -> predicts_count items (stored_count info) ->
    analyze_objects mode family info rows body = Some r ->
    check (row items info) body r.
  Proof.
    intros Hrows Hcount. rewrite /analyze_objects. destruct (check_scope _ _ _) eqn:Hscope;
      last discriminate. intros Hresult.
    apply (infer_objects_sound body [] items info rows [true] r);
      [by constructor; last constructor|done|done|done|done].
  Qed.
End Soundness.
