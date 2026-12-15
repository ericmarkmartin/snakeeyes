From Stdlib Require Import Bool Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Identity.

Section Analysis.
  Context `{EqDecision Id}.
  Variable receivers : duo Id.
  Implicit Types (xs : list Id) (hs : list hint) (x y : Id) (μ : nat -> Id).

  (* Distinct origins may denote the same object. Sharing an origin
     proves equality, so testing one copy also refines the others. *)
  Definition describes μ n y h :=
    origin h < n ∧ y = μ (origin h) ∧ identity_of receivers y ∈ candidates h.

  Definition valid_hints xs hs :=
    ∃ μ, Forall2 (describes μ (length hs)) xs hs.

  Lemma hint_count xs hs : valid_hints xs hs -> length xs = length hs.
  Proof. intros [μ H]. by apply (Forall2_length _ _ _ H). Qed.

  Local Lemma later_bound μ ν n xs hs :
    Forall2 (describes μ n) xs hs ->
    (∀ k, k < n -> ν k = μ k) ->
    Forall2 (describes ν (S n)) xs hs.
  Proof.
    intros H Hagree. induction H as [|x h xs hs [Hlt [-> Hin]] _ IH]; first constructor.
    constructor; last done. unfold describes. rewrite Hagree; last done. by split; first lia.
  Qed.

  Lemma fresh_origin xs hs y :
    valid_hints xs hs -> valid_hints (y::xs) (fresh_hint hs::hs).
  Proof.
    intros [μ H]. set (ν := λ k, match decide (k = length hs) with left _ => y | right _ => μ k end).
    exists ν. constructor.
    - rewrite /describes /fresh_hint /= /ν decide_True; last done.
      split; first lia. split; first done.
      rewrite !elem_of_cons. destruct (identity_of receivers y) as [[|]|]; tauto.
    - apply (later_bound μ ν (length hs)); first exact H.
      intros k Hlt. unfold ν. destruct (decide (k = length hs)); [lia|done].
  Qed.

  Lemma copy_origin xs hs i h :
    valid_hints xs hs -> hs !! i = Some h ->
    ∃ y, xs !! i = Some y ∧ valid_hints (y::xs) (h::hs).
  Proof.
    intros [μ H] Hi.
    destruct (Forall2_lookup_r _ _ _ _ _ H Hi) as (y & Hy & Hdesc).
    exists y. split; first done. exists μ.
    apply (later_bound μ μ (length hs)); last done. by constructor.
  Qed.

  Lemma known_origin xs hs i h s :
    separate receivers -> valid_hints xs hs -> hs !! i = Some h ->
    known_receiver h = Some s -> xs !! i = Some (pick receivers s).
  Proof.
    intros Hsep [μ H] Hi Hknown.
    destruct (Forall2_lookup_r _ _ _ _ _ H Hi) as (y & Hy & _ & _ & Hin).
    unfold known_receiver in Hknown.
    destruct (candidates h) as [|[t|] [|u rest]]; try discriminate.
    injection Hknown as ->. apply list_elem_of_singleton in Hin.
    by apply (identity_exact receivers y s Hsep) in Hin as ->.
  Qed.

  Local Lemma consistent_test y h s same :
    separate receivers -> identity_of receivers y ∈ candidates h ->
    bool_decide (y = pick receivers s) = same ->
    identity_of receivers y ∈ possible s same h.
  Proof.
    intros Hsep Hin <-. apply list_elem_of_filter. split; last done.
    apply bool_decide_ext. by apply identity_exact.
  Qed.

  Local Lemma refine_all_valid μ n xs hs key s same :
    separate receivers ->
    Forall2 (describes μ n) xs hs ->
    bool_decide (μ key = pick receivers s) = same ->
    Forall2 (describes μ n) xs (refine_all s same key hs).
  Proof.
    intros Hsep Hdesc Hanswer. induction Hdesc as [|x h xs hs Hhere _ IH]; first constructor.
    constructor; last done. rewrite /refine_one. destruct (decide (origin h = key)) as [Heq|Heq]; last done.
    destruct Hhere as [Hlt [Hx Hin]]. split; first done. split; first done.
    apply consistent_test; [done|done|]. by rewrite Hx Heq.
  Qed.

  Theorem refine_origin xs hs i h y s same :
    separate receivers -> valid_hints xs hs ->
    hs !! i = Some h -> xs !! i = Some y ->
    bool_decide (y = pick receivers s) = same ->
    reachable_test s same h = true ∧ valid_hints xs (refine_all s same (origin h) hs).
  Proof.
    intros Hsep [μ H] Hi Hy Hanswer.
    destruct (Forall2_lookup_lr _ _ _ _ _ _ H Hy Hi) as [_ [Heq Hin]]. split.
    - apply bool_decide_eq_true_2. intros Hnone.
      have Hvalid := consistent_test _ _ _ _ Hsep Hin Hanswer. by rewrite Hnone elem_of_nil in Hvalid.
    - exists μ. rewrite /refine_all length_fmap.
      eapply refine_all_valid; [done|exact H|by rewrite -Heq].
  Qed.

  Lemma start_origins :
    separate receivers -> valid_hints [receivers.1; receivers.2] initial_hints.
  Proof.
    intros Hsep. exists (λ n, match n with 0 => receivers.1 | _ => receivers.2 end).
    constructor; last constructor; last constructor.
    - split; first by simpl; lia. split; first done. apply list_elem_of_singleton.
      by apply identity_exact.
    - split; first by simpl; lia. split; first done. apply list_elem_of_singleton.
      by apply identity_exact.
  Qed.
End Analysis.
