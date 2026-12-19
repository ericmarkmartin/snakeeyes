From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Interop.
From SnakeEyes.Iris Require Import Contract Effects Methods ItemCalls Interop.
From SnakeEyes.Palladium Require Import Expression GetattrGuard PairEntry.

(* Install a guarded two-operand implementation in front of any
   existing dispatcher. The fallback still receives the callable
   and all arguments and may itself enter a Python or native frame. *)
Module GuardedPair.
  Section Selection.
    Context {W Id : Type}.
    Variable strings : text_model W Id Id.
    Variable known : W -> Id -> bool.
    Variable api : expression_runtime W Id.
    Local Notation kind := (destination Empty_set unit).

    Definition choose f xs w : kind :=
      match Getattr.candidate strings known f xs w with
      | Some _ => NativeEntry tt
      | None => OtherEntry
      end.
    Definition calls := CallSemantics choose (λ _, call_object api).
    Lemma original : call calls = call_object api.
    Proof. done. Qed.

    Definition unicode w n := is_Some (payload strings w n).
    Lemma chosen f xs w :
      resolve calls f xs w = NativeEntry tt <->
      ∃ x n, xs = [x;n] ∧ known w f = true ∧ unicode w n.
    Proof.
      change (resolve calls) with choose.
      split.
      - unfold choose. destruct (Getattr.candidate _ _ _ _ _) as [[x n]|] eqn:H; last done.
        intros _. exists x,n. by apply Getattr.hit.
      - intros (x & n & H). unfold choose.
        by rewrite (proj2 (Getattr.hit strings known f xs w x n) H).
    Qed.

    Lemma miss f xs w :
      resolve calls f xs w = OtherEntry <-> Getattr.candidate strings known f xs w = None.
    Proof.
      change (resolve calls) with choose. unfold choose.
      by destruct (Getattr.candidate _ _ _ _ _); split.
    Qed.

    Lemma route (action : Id -> Id -> effect W Id Id) :
      (∀ w f x n, known w f = true -> unicode w n -> ∀ r t,
        action x n w r t -> call_object api f [x;n] w r t) ->
      PairEntry.routed (λ w _, unicode w) action calls (NativeEntry tt).
    Proof.
      intros H f xs w Hk.
      apply chosen in Hk as (x & n & -> & Hf & Hn).
      exists x,n. do 2 (split; first done). by apply H.
    Qed.

    Context {Σ : gFunctors}.
    Local Notation args := (Id * list Id)%type.
    Local Notation result := (api_result Id Id).
    Local Notation entry := (binding Σ args result).
    Variable runtime : W -> option Id -> iProp Σ.
    Variable hold : Id -> iProp Σ.
    Variable guard : binding Σ args kind.
    Variable hit fallback : entry.
    Local Notation refs := (positional_refs hold).
    Definition dispatch (k : kind) := if k is NativeEntry _ then hit else fallback.

    (* Only the misses require a fallback implementation. This lets
       the general interpreter know nothing about the optimized case. *)
    Definition on_miss :=
      (□ ∀ f xs w, ⌜Getattr.candidate strings known f xs w = None⌝ -∗
        hold f -∗ refs xs -∗ runtime w None -∗
        run_effect runtime fallback (f,xs) (call_object api f xs) w
          (λ out _, hold f ∗ refs xs ∗ success_refs hold out))%I.

    Lemma general_dispatch :
      item_call_spec runtime hold refs hold (call_object api) fallback -∗ on_miss.
    Proof.
      iIntros "#H !>" (f xs w _) "Hf Hxs Hw". by iApply ("H" with "Hf Hxs Hw").
    Qed.

    (* A table fixed at some earlier world is safe only with evidence
       that the decision still agrees at the invocation site. *)
    Definition cached (base : W) : binding Σ args kind.
    Proof.
      refine {| run := λ a Φ, Φ (choose a.1 a.2 base) |}.
      iIntros (a Φ Ψ) "H Hk". by iApply "Hk".
    Defined.

    Lemma cached_guard base :
      (∀ f xs w, choose f xs base = choose f xs w) ->
      ⊢ resolution calls runtime hold (cached base).
    Proof.
      intros Hstable. iIntros "!>" (f xs w) "Hf Hxs Hw".
      rewrite /cached /=. iFrame. iPureIntro. apply Hstable.
    Qed.

    Theorem install :
      resolution calls runtime hold guard -∗
      body_spec calls runtime hold (NativeEntry tt) hit -∗
      on_miss -∗ call_spec calls runtime hold (item_selection guard dispatch).
    Proof.
      iIntros "#Hg #Hhit #Hmiss".
      iApply (link with "Hg"). iIntros "!>" ([p|[]|]); [destruct p|done|].
      iIntros "!>" (f xs w Hk) "Hf Hxs Hw".
      iApply ("Hmiss" with "[] Hf Hxs Hw"). by iPureIntro; apply miss.
    Qed.
  End Selection.
End GuardedPair.
