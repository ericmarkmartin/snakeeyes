From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Exception Objects.
From SnakeEyes.Iris Require Import Contract Ownership.

(* An absent result and a handle to Python None are distinct. Each binding
   explains how its values denote handles and what owning one entails. *)
Section References.
  Context {Σ : gFunctors} {W O H V E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable owns : H -> O -> iProp Σ.

  Definition optional_owned (obj : option O) (v : V) : iProp Σ :=
    match obj with
    | None => ⌜denotes v None⌝%I
    | Some o => (∃ p, ⌜denotes v (Some p)⌝ ∗ owns p o)%I
    end.

  Definition owned_result (out : api_result O E) after v : iProp Σ :=
    match out with
    | Returned o => (optional_owned (Some o) v ∗ runtime after None)%I
    | Raised err => (optional_owned None v ∗ runtime after (Some err))%I
    end.

  Definition owned_post (action : api_result O E -> W -> Prop) v : iProp Σ :=
    (∃ out after, ⌜action out after⌝ ∗ owned_result out after v)%I.

  (* Recheck the correspondence in the current world. A snapshot taken
     before a callback has a different world index. *)
  Definition current_borrow (live_at : W -> O -> Prop) (handle : W -> O -> H)
      (w : W) (obj : option O) (v : V) : Prop :=
    match obj with
    | Some o => live_at w o /\ denotes v (Some (handle w o))
    | None => denotes v None
    end.

  Variable argument : H -> option O -> iProp Σ.
  Variable retained : option O -> H -> iProp Σ.

  Definition retain_spec (entry : binding Σ H unit) : iProp Σ :=
    (□ ∀ p obj w err, argument p obj -∗ runtime w err -∗
      run entry p (λ _, argument p obj ∗ retained obj p ∗ runtime w err))%I.

  Variable release : O -> option E -> W -> W -> Prop.

  Definition release_effect (obj : option O) err w after :=
    match obj with None => after = w | Some o => release o err w after end.

  Definition release_spec (entry : binding Σ V unit) : iProp Σ :=
    (□ ∀ v obj w err, optional_owned obj v -∗ runtime w err -∗
      run entry v (λ _, ∃ after, ⌜release_effect obj err w after⌝ ∗ runtime after err))%I.
End References.

Section Indicator.
  Context {Σ : gFunctors} {W V E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable reference : option E -> V -> iProp Σ.
  Variable release : option E -> E -> W -> W -> Prop.

  Definition take_spec (get : binding Σ unit V) : iProp Σ :=
    (□ ∀ w err, runtime w err -∗
       run get tt (λ v, reference err v ∗ runtime w None))%I.

  Definition replace_spec (put : binding Σ V unit) : iProp Σ :=
    (□ ∀ w old next v, reference next v -∗ runtime w old -∗
       run put v (λ _, ∃ after, ⌜clear_effect (release next) old w after⌝ ∗
                       runtime after next))%I.

  (* A move out and straight back in, including an empty indicator.
     Clearing on take means no old exception can be finalized on replace. *)
  Lemma take_replace get put w err :
    take_spec get -∗ replace_spec put -∗ runtime w err -∗
    run get tt (λ v, run put v (λ _, runtime w err)).
  Proof.
    iIntros "#Hget #Hput Hw". iApply (run_wand with "(Hget Hw)").
    iIntros (v) "[Hreference Hw]". iApply (run_wand with "(Hput Hreference Hw)").
    iIntros (u) "H". iDestruct "H" as (after Hafter) "Hw".
    simpl in Hafter. by subst after.
  Qed.
End Indicator.

(* An object-graph realization of the ownership part of a runtime state.
   Concrete machine state and other runtime invariants are separate. *)
Section Graph.
  Context `{Countable Id, !objectsG Σ Id}.
  Context {E : Type}.
  Variable γ : object_names.
  Variable exception_object : E -> Id.

  Definition indicator_root (err : option E) : iProp Σ :=
    match err with None => emp%I | Some e => root γ (exception_object e) end.

  Definition graph_state (h : object_heap Id) err : iProp Σ :=
    (∃ roots, object_store γ h roots ∗ indicator_root err)%I.

  Lemma indicator_transfer h err :
    graph_state h err ⊣⊢ indicator_root err ∗ graph_state h None.
  Proof.
    iSplit.
    - iIntros "H". iDestruct "H" as (roots) "[Hstore $]". iExists roots. by iFrame.
    - iIntros "[Hroot H]". iDestruct "H" as (roots) "[Hstore _]". iExists roots. by iFrame.
  Qed.

  Lemma pending_live h e :
    graph_state h (Some e) -∗ ⌜live h (exception_object e)⌝.
  Proof.
    iIntros "H". iDestruct "H" as (roots) "[Hstore Hroot]".
    iApply (root_live with "Hstore Hroot").
  Qed.

  Lemma graph_acquire h err x :
    live h x -> graph_state h err ==∗ graph_state h err ∗ root γ x.
  Proof.
    iIntros (Hx) "H". iDestruct "H" as (roots) "[Hstore Hindicator]".
    iMod (root_acquire _ _ _ x Hx with "Hstore") as "[Hstore $]".
    iModIntro. iExists _. by iFrame.
  Qed.

  (* This releases the logical root. A collector or finalizer may make
     separate heap changes under its own protocol. *)
  Lemma graph_release h err x :
    graph_state h err -∗ root γ x ==∗ graph_state h err.
  Proof.
    iIntros "H Hx". iDestruct "H" as (roots) "[Hstore Hindicator]".
    iMod (root_release with "Hstore Hx") as "Hstore".
    iModIntro. iExists _. by iFrame.
  Qed.
End Graph.
