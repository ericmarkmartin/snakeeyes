From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Scope Analysis Infer ReturnObject ReturnResources ReturnTyping ReturnCalls FrameAnalysis.

Section Marks.
  Context {Id : Type}.
  Implicit Types (x : Id) (items : list Id) (flags : list bool) (rows : option (list bool)).

  Lemma exact_marks `{EqDecision Id} x items : marks x items (alias_bits x items).
  Proof.
    induction items as [|y ys IH]; first constructor.
    constructor; last exact IH. by apply bool_decide_eq_true_1.
  Qed.

  Lemma marks_after mode f x items rows :
    item_marks x items rows ->
    item_marks x (next_items f x items) (rows_after mode f rows).
  Proof.
    destruct mode, f, rows; simpl; try done; intros H; try constructor.
    all: apply Forall2_app; [done|by constructor; last constructor].
  Qed.

  Lemma marked_lookup x items flags i b :
    marks x items flags -> flags !! i = Some b ->
    ∃ y, items !! i = Some y ∧ (b = true -> y = x).
  Proof. intros Hmarks Hi. exact (Forall2_lookup_r _ _ _ _ _ Hmarks Hi). Qed.

  Lemma marked_receiver x items flags i :
    marks x items flags -> flags !! i = Some true -> items !! i = Some x.
  Proof.
    intros Hmarks Hi. destruct (marked_lookup _ _ _ _ _ Hmarks Hi) as (y & Hy & Heq).
    by rewrite (Heq eq_refl) in Hy.
  Qed.

  Lemma index_marks x items flags n :
    marks x items flags ->
    match at_index flags n with
    | Some b => ∃ y, at_index items n = Some y ∧ (b = true -> y = x)
    | None => at_index items n = None
    end.
  Proof.
    intros H. rewrite /at_index. destruct (Z.ltb n 0); first done.
    generalize (Z.to_nat n). induction H; intros [|i]; simpl; try done.
    - by eexists.
    - apply IHForall2.
  Qed.
End Marks.

(* Unknown locals keep their independent roots. The unique payload
   permission sits with the original receiver at the end of the frame. *)
Definition receiver_env {Σ W Id} (ys : list Id) (Γ : environment Σ W Id) :=
  ((λ y, (y,unknown)) <$> ys) ++ Γ.

Section Locals.
  Context {Σ : gFunctors} {W Id : Type}.
  Implicit Types (Γ : environment Σ W Id) (ys : list Id).

  Lemma receiver_names ys Γ : names (receiver_env ys Γ) = ys ++ names Γ.
  Proof. induction ys; first done. simpl. by rewrite IHys. Qed.

  Lemma receiver_evidence ys Γ (w : W) :
    evidence (receiver_env ys Γ) w ⊣⊢ evidence Γ w.
  Proof. induction ys; first done. rewrite -IHys /evidence /= left_id. done. Qed.
End Locals.

Section Result.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η : gname.
  Implicit Types (w : sequence_state Id) (r : object_report) (x : Id).

  Definition carries shape w x : iProp Σ :=
    match shape with
    | NeverReturns => False%I
    | LiveResult => emp%I
    | SequenceResult family info =>
        (∃ header items, ⌜predicts_count items (stored_count info)⌝ ∗
          sequence_type γ η header family items (known_slot info) w x)%I
    end.

  Definition object_facts r w (out : api_result Id Id) :=
    match out with
    | Returned y => carries (delivers_shape r) w y
    | Raised e => ⌜may_error r = true ∧ e = fault⌝%I
    end.

  Lemma allow_failure b r w out :
    object_facts r w out ⊢ object_facts (add_failure b r) w out.
  Proof.
    destruct out; first done. rewrite /object_facts /=.
    iIntros "%Herror". destruct Herror as [He ->]. by rewrite He orb_true_r.
  Qed.
End Result.

(* When a known sequence escapes, it is the original receiver.
   A root returned from an arbitrary payload cell carries no such
   equality. The weaker object_facts is enough for old callers. *)
Definition shape_alias {Id} (x : Id) shape (y : Id) :=
  match shape with SequenceResult _ _ => y = x | _ => True end.

Definition shape_widens a b := a = NeverReturns ∨ a = b ∨ b = LiveResult.

Lemma merge_shape_sound a b :
  shape_widens a (merge_shape a b) ∧ shape_widens b (merge_shape a b).
Proof.
  unfold shape_widens, merge_shape. destruct a, b;
    repeat case_decide; intuition congruence.
Qed.

Section Tracked.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable fault x : Id.
  Variable γ : object_names.
  Variable η : gname.
  Implicit Types (w : sequence_state Id) (r : object_report) (out : api_result Id Id).
  Local Notation facts := (object_facts fault γ η).

  Definition tracked_result r w out : iProp Σ :=
    match out with
    | Returned y => ⌜shape_alias x (delivers_shape r) y⌝ ∗ facts r w out
    | Raised _ => facts r w out
    end%I.

  Lemma forget_alias r w out : tracked_result r w out ⊢ facts r w out.
  Proof. destruct out; [by iIntros "[_ $]"|done]. Qed.

  Lemma tracked_allow_failure b r w out :
    tracked_result r w out ⊢ tracked_result (add_failure b r) w out.
  Proof. destruct out; [done|apply allow_failure]. Qed.

  Lemma weaken_shape a b w out :
    shape_widens (delivers_shape a) (delivers_shape b) ->
    (may_error a = true -> may_error b = true) ->
    tracked_result a w out ⊢ tracked_result b w out.
  Proof.
    intros Hshape Herror. destruct out as [y|e].
    - rewrite /tracked_result /object_facts.
      destruct Hshape as [->|[->| ->]]; [by iIntros "[_ []]"|done|by iIntros "_"].
    - iIntros "[%Ha ->]". by iPureIntro; split; first apply Herror.
  Qed.
End Tracked.
