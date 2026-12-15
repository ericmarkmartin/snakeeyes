From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result.
From SnakeEyes.Iris Require Import Contract Ownership Reference Size.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing
  Identity FrameFacts ActionUpdate.

(* A hidden outcome changes the evidence available after a callback.
   Both alternatives use the same root list and the same handler.
   The exception itself remains a separate root. *)
Section Choice.
  Context {Σ : gFunctors} {W Id : Type}.
  Implicit Types (Γ Δ : environment Σ W Id) (A B : Prop) (e : Id).

  Definition alternatives Γ Δ A B w :=
    ((⌜A⌝ ∗ evidence Δ w) ∨ (⌜B⌝ ∗ evidence Γ w))%I.

  Definition caught_env Γ Δ A B e : environment Σ W Id :=
    (e,λ w _, alternatives Γ Δ A B w) :: receiver_env (names Γ) [].

  Lemma caught_names Γ Δ A B e :
    names (caught_env Γ Δ A B e) = e::names Γ.
  Proof.
    change (e :: names (receiver_env (Σ := Σ) (W := W) (names Γ) []) = e::names Γ).
    by rewrite receiver_names app_nil_r.
  Qed.

  Lemma caught_evidence Γ Δ A B e w :
    evidence (caught_env Γ Δ A B e) w ⊣⊢ alternatives Γ Δ A B w.
  Proof.
    rewrite /caught_env /evidence big_sepL_cons -/(evidence _ _) receiver_evidence.
    by rewrite /evidence big_sepL_nil right_id.
  Qed.

  Lemma unmarked_local Γ e w :
    evidence ((e,unknown)::Γ) w ⊣⊢ evidence Γ w.
  Proof. by rewrite /evidence big_sepL_cons /unknown left_id. Qed.
End Choice.

Section Action.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id)}.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation core := (graph_runtime heap γ id extra).
  Implicit Types (Γ Δ : environment Σ W Id) (A B : Prop) (e : Id).

  (* Once the delegated call has returned, signaling an exception
     changes only the indicator. An earlier failure keeps its own
     state, including any resources promised on that failure path. *)
  Lemma finish_action (action : Id -> W -> api_result unit Id -> W -> Prop)
      (fault x : Id) Γ Δ A B :
    (∀ w, core w None ==∗ core w (Some fault)) ->
    (∀ token, operation_typed γ token heap extra action Γ x
      (try_post Δ (λ e, (e,unknown)::Γ) A (λ e, e = fault ∧ B))) ->
    operation_typed γ δ heap extra (finishing fault action) Γ x
      (try_post Δ (caught_env Γ Δ A B) A (λ e, e = fault)).
  Proof.
    intros Hraise Haction.
    have Hupdate := proj1 (operation_update (ghost_varG0 := ghost_varG0) γ heap extra
      action Γ x _) Haction.
    apply typed_by_update. iIntros (w) "Hx Hw Henv".
    iDestruct (Hupdate w with "Hx Hw Henv") as "(%Hprogress & Hstep)".
    iSplit.
    { iPureIntro. destruct Hprogress as (r & z & Hstep).
      exists r, z, r. split; [done|by left]. }
    iIntros (out after [prior [Hact Hend]]).
    iMod ("Hstep" $! prior after with "[]") as "(Hx & Hw & Hpost)"; first done.
    destruct prior as [[]|e].
    - destruct Hend as [-> | ->]; first by iFrame.
      iMod (Hraise with "Hw") as "Hw". iModIntro. iFrame "Hx Hw".
      rewrite /try_post caught_evidence. iSplit; first done. by iLeft.
    - iDestruct "Hpost" as "[%He Henv]". destruct He as [-> HB].
      have -> : out = Raised fault by tauto.
      iModIntro. iFrame "Hx Hw". rewrite /try_post caught_evidence. iSplit; first done.
      iRight. iSplit; first done. by iEval (rewrite unmarked_local) in "Henv".
  Qed.

  Context {Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Local Notation check := (typed_regs m γ δ heap extra).

  Lemma type_caught Γ Δ A B e zs body Q :
    names Δ = names Γ ->
    (A -> check ((e,unknown)::Δ) zs body Q) ->
    (B -> check ((e,unknown)::Γ) zs body Q) ->
    check (caught_env Γ Δ A B e) zs body Q.
  Proof.
    intros Hnames Hyes Hno.
    eapply TyCases with (L := (e,unknown)::Δ) (R := (e,unknown)::Γ) (A := A) (B := B).
    - by rewrite caught_names -Hnames.
    - by rewrite caught_names.
    - intros w. rewrite caught_evidence !unmarked_local. by iIntros "$".
    - exact Hyes.
    - exact Hno.
  Qed.
End Action.
