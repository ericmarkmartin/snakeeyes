From Stdlib Require Import Bool ZArith.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Pending Typing Scope.

(* A known non-returning call still has a syntactic continuation.
   Make its environment impossible while preserving every identity. *)
Definition unreachable {Σ W Id} (Γ : environment Σ W Id) : environment Σ W Id :=
  match Γ with
  | [] => []
  | (x,_)::rest => (x,λ _ _, False%I)::rest
  end.

Lemma same_unreachable_names {Σ W Id} (Γ : environment Σ W Id) :
  names (unreachable Γ) = names Γ.
Proof. by destruct Γ as [|[x R] rest]. Qed.

Section Unreachable.
  Context {W Slot F : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (machine_state W Id)}.
  Variable m : runtime_model W Id Slot F.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation env := (environment Σ W Id).
  Local Notation check := (typed_regs m γ δ heap extra).
  Implicit Types (Γ : env).

  Definition impossible Γ := ∀ w, evidence Γ w -∗ False.

  Lemma no_operation {A} Γ (action : Id -> W -> Result.api_result A Id -> W -> Prop) x K :
    impossible Γ -> operation_typed γ δ heap extra action Γ x K.
  Proof.
    iIntros (Hempty w) "_ _ Henv". by iDestruct (Hempty w with "Henv") as "[]".
  Qed.

  Lemma type_impossible body Γ zs Q :
    separate_indicator extra ->
    impossible Γ -> check_scope (length (names Γ)) (length zs) body = true ->
    check Γ zs body Q.
  Proof.
    intros Hsep. induction body as [i next IH|f i next IH|i|z|i next IH|i yes IHyes no IHno|
      i|i n next IH|f i yes IHyes no IHno|i] in Γ, zs |- *;
      intros Hempty Hscope; simpl in Hscope;
      rewrite ?andb_true_iff ?Nat.ltb_lt -?lookup_lt_is_Some in Hscope.
    - destruct Hscope as [[x Hi] Hnext].
      eapply TyCopy; first exact Hi. apply IH; last done.
      iIntros (w) "[_ Henv]". by iApply Hempty.
    - destruct Hscope as [[x Hi] Hnext].
      eapply TyCall with (Δ := Γ); [exact Hi|done|by apply no_operation|by apply IH].
    - destruct Hscope as [x Hi]. eapply TyLength; [exact Hi|by apply no_operation].
    - apply TyConstant. iIntros (w) "Henv". by iDestruct (Hempty w with "Henv") as "[]".
    - destruct Hscope as [[x Hi] _].
      eapply TyBindLength with (D := λ _, Γ) (P := λ _, False);
        [exact Hi|by apply no_operation|done|done].
    - destruct Hscope as [[[z Hi] Hyes] Hno].
      eapply TyIfZero; [exact Hi|intros _; by apply IHyes|intros _; by apply IHno].
    - destruct Hscope as [z Hi]. eapply TyReturnScalar; first exact Hi.
      iIntros (w) "Henv". by iDestruct (Hempty w with "Henv") as "[]".
    - destruct Hscope as [[x Hi] _].
      eapply TyBindItem with (D := λ _, Γ) (P := λ _, False);
        [exact Hi|by apply no_operation|done|done].
    - destruct Hscope as [[[x Hi] _] _].
      eapply TyTryCall with (Δ := Γ) (D := λ _, Γ) (N := False) (P := λ _, False);
        [exact Hi|done|done|by apply no_operation|done|done|done].
    - destruct Hscope as [e Hi]. eapply TyRaiseLocal; [exact Hi|done| |].
      + iIntros (w) "_ Henv". by iDestruct (Hempty w with "Henv") as "[]".
      + iIntros (w) "Henv". by iDestruct (Hempty w with "Henv") as "[]".
  Qed.

  Lemma type_unreachable Γ zs i x next Q :
    separate_indicator extra -> names Γ !! i = Some x ->
    check_scope (length (names Γ)) (length zs) next = true ->
    check (unreachable Γ) zs next Q.
  Proof.
    intros Hsep Hi Hscope. apply type_impossible; [done| |by rewrite same_unreachable_names].
    destruct Γ as [|[y R] rest].
    - rewrite /names /= lookup_nil in Hi. discriminate.
    - by iIntros (w) "[[] _]".
  Qed.
End Unreachable.
