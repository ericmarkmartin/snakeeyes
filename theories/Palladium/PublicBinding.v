From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Interop.
From SnakeEyes.Iris Require Import Contract Effects ItemCalls Interop.
From SnakeEyes.Palladium Require Import FrameProjection.

(* Hide the actual private state but keep its linear representation.
   Only a witness from this binding can be opened on the next call,
   including after exceptions. A binding may combine a machine-state
   token, an object graph and implementation-private resources here. *)
Definition public_state {Σ : gFunctors} {V W E : Type}
    (view : V -> W) (valid : V -> Prop) (runtime : V -> option E -> iProp Σ) w err :=
  (∃ v, ⌜view v = w ∧ valid v⌝ ∗ runtime v err)%I.

Section Projection.
  Context {Σ : gFunctors} {V W E : Type}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable runtime : V -> option E -> iProp Σ.
  Local Notation visible := (public_state view valid runtime).

  Lemma package_state v err : valid v -> runtime v err -∗ visible (view v) err.
  Proof. iIntros (Hv) "Hr". iExists v. by iFrame. Qed.

  (* The actual and public relations may have different worlds. They
     use the very same binding, input loans, result and error identity.
     No choice of a validating concrete result is made by the client. *)
  Lemma project_item_spec {A B R : Type} left right own
      (abstract : A -> B -> effect W R E) (actual : A -> B -> effect V R E) entry :
    (∀ x y v r t, actual x y v r t -> valid v ->
       abstract x y (view v) r (view t) ∧ valid t) ->
    item_call_spec runtime left right own actual entry -∗
    item_call_spec visible left right own abstract entry.
  Proof.
    intros Hstep. iIntros "#H !>" (x y w) "Hx Hy Hr".
    iDestruct "Hr" as (v [<- Hv]) "Hv".
    iApply (run_wand entry with "(H Hx Hy Hv)"). iIntros (out) "Hpost".
    iDestruct "Hpost" as (t Hrun) "[Hloans Ht]".
    destruct (Hstep _ _ _ _ _ Hrun Hv) as [Habs Ht].
    iExists (view t). iFrame "Hloans". iSplit; first done.
    by iApply package_state.
  Qed.

  Context {U : Type}.
  Variable outer : W -> U.
  Variable ok : W -> Prop.

  Lemma public_layers u err :
    public_state outer ok visible u err ⊣⊢
    public_state (outer ∘ view) (λ v, (valid v ∧ ok (view v))%type) runtime u err.
  Proof.
    iSplit.
    - iDestruct 1 as (w [<- Hw]) "H". iDestruct "H" as (v [<- Hv]) "H".
      iExists v. iFrame. by iPureIntro.
    - iDestruct 1 as (v [<- [Hv Hw]]) "H". iExists (view v). iSplit; first done.
      by iApply package_state.
  Qed.
End Projection.

Section Calls.
  Context {Σ : gFunctors} {V W Id F N G M : Type}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable runtime : V -> option Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable public : call_semantics W Id Id F N.
  Variable actual : call_semantics V Id Id G M.

  Theorem project_call_spec entry :
    projects_calls view valid (call public) (call actual) ->
    call_spec actual runtime hold entry -∗
    call_spec public (public_state view valid runtime) hold entry.
  Proof. apply project_item_spec. Qed.
End Calls.
