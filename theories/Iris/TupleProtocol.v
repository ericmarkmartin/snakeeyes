From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Length Indexed TupleView GraphTuple.
From SnakeEyes.Iris Require Import Contract Effects ObjectCall Ownership Loan Size Sequence
  ContainerSize Realization GraphRead GraphHandles GraphIndicator GraphTuple.
Local Open Scope Z_scope.

Section TupleProtocols.
  Context `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable m : Z.
  Variable cls exc : Id.
  Local Notation runtime := (tuple_runtime γ η exc).
  Local Notation rest := (indicator_state η (reserve γ exc)).
  Local Notation handle := (graph_handle γ).
  Local Notation count := (tuple_count m).
  Local Notation direct := (graph_read γ count).

  (* A caller can lend a fractional object fact. The class check is
     required for object and sequence dispatch, never for direct reads. *)
  Definition builtin_handle (p x : Id) : iProp Σ :=
    (handle p x ∗ ∃ q d xs, object_fact γ x q d ∗
      ⌜kind d = TupleItems xs ∧ class_id d = cls ∧ Z.of_nat (length xs) <= m⌝)%I.

  Lemma builtin_evidence p x h err :
    builtin_handle p x -∗ runtime h err -∗
    ⌜p = x ∧ ∃ xs, exact_tuple m cls h x xs⌝.
  Proof.
    iIntros "[[%Hp _] H] Hw". iDestruct "H" as (q d xs) "[Hd %Hshape]".
    iDestruct (current_fact γ id rest with "Hw Hd") as %Hd.
    iPureIntro. split; first done. exists xs.
    destruct Hshape as (Hkind & Hclass & Hlen). by eapply exact_tuple_record.
  Qed.

  Lemma tuple_payload_size_spec :
    ⊢ container_size_spec (tuple_sizes m) runtime handle ContainerSize.TupleItems direct.
  Proof.
    iIntros "!>" (p x h k Hk) "[-> Hx] Hw".
    iApply (read_current_graph γ id rest count x h None k _ Hk with "Hw").
    iIntros "Hw". by iFrame.
  Qed.

  Definition measured_tuple : binding Σ Id (api_result (length_value m) Id).
  Proof.
    refine {| run := λ x Φ, run direct x (λ k, Φ (Returned k)) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (k) "H". by iApply "Hk".
  Defined.

  Lemma realize_measured_tuple : realizable measured_tuple.
  Proof.
    iIntros (x Φ) "H". iMod (realize_read γ count x _ with "H") as (k) "H".
    by iExists (Returned k).
  Qed.

  Lemma builtin_length_slot : tuple_slot (Id := Id) m id (tuple_measure m) tt.
  Proof.
    intros h x d xs out after Hd Hkind (k & Hk & -> & ->).
    exists k. split; first done. split; last done.
    apply (tuple_count_exact m h x xs k); last done. apply read_tuple_exact. by exists d.
  Qed.

  Lemma builtin_slot_present h x xs :
    exact_tuple m cls h x xs -> class_lookup id (builtin_class cls) h x = Some tt.
  Proof.
    intros (Hxs & Hb & _). apply read_tuple_exact in Hxs as (d & Hd & _).
    rewrite /builtin_tuple Hd in Hb. by rewrite /class_lookup /builtin_class /= Hd Hb.
  Qed.

  Lemma tuple_object_size_spec :
    ⊢ generic_size_spec m (class_lookup id (builtin_class cls)) (λ _ _ _ _, False%type)
      (tuple_measure m) runtime builtin_handle measured_tuple.
  Proof.
    iIntros "!>" (p x h) "Hp Hw".
    iDestruct (builtin_evidence with "Hp Hw") as %(-> & xs & Hxs).
    destruct (tuple_count_complete m h x xs (proj1 Hxs) (proj2 (proj2 Hxs))) as (k & Hk & _).
    iApply (read_current_graph γ id rest count x h None k _ Hk with "Hw").
    iIntros "Hw". iExists h. iFrame. iPureIntro.
    eapply Dispatch; first exact (builtin_slot_present h x xs Hxs). by exists k.
  Qed.

  (* Preparation supplies the normalized index to the very same owned
     read used for the direct API. The result owns its own reference. *)
  Definition tuple_get :=
    loan_binding (graph_read γ (prepare_tuple m)) (tuple_acquire γ η exc).

  Lemma realize_tuple_get : realizable tuple_get.
  Proof. apply realize_loan; [apply realize_read|apply realize_tuple_acquire]. Qed.

  Definition tuple_fetch :=
    owned_binding (E := Id) (@eq (option Id)) handle tuple_get.

  Lemma realize_tuple_fetch : realizable tuple_fetch.
  Proof. apply realize_owned. apply realize_tuple_get. Qed.

  Lemma tuple_get_spec :
    ⊢ get_spec runtime builtin_handle (@eq Z) (tuple_sequence m cls exc) tuple_fetch.
  Proof.
    iIntros "!>" (p i x h n ->) "Hp Hw".
    iDestruct (builtin_evidence with "Hp Hw") as %(-> & xs & Hxs).
    iApply (read_current_graph γ id rest (prepare_tuple m) _ _ _ _ _
      (prepare_exact m cls h x xs n Hxs) with "Hw").
    iIntros "Hw". iDestruct "Hp" as "[Hx Hproof]".
    iPoseProof (run_tuple_owned γ η exc x h xs (tuple_index xs n) (proj1 Hxs)
      with "Hx Hw") as "H".
    iApply (run_wand with "H"). iIntros (v) "[Hx H]".
    iDestruct "H" as (out after Hread) "Hout".
    iExists out. iEval (rewrite -result_reference_equiv) in "Hout".
    iDestruct "Hout" as "[Href Hw]". iFrame "Href". iExists after.
    iFrame. iPureIntro. by apply (tuple_sequence_read m cls exc h x xs n out after Hxs).
  Qed.
End TupleProtocols.
