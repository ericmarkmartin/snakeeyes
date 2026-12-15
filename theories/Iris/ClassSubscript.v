From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Subscript.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods OperatorPhase LengthConversion
  ItemCalls.

Section ClassMethod.
  Context {Σ : gFunctors} {W O E : Type} {m : Z}.
  Variable model : subscript_model W O E m.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation args := (O * O)%type.
  Local Notation result := (api_result O E).
  Local Notation op := (binding Σ args result).
  Local Notation refs := (success_refs hold).
  Local Notation disabled := (disabled_getitem model).
  Local Notation resolve := (class_resolution model).
  Local Notation lookup := (class_getitem model).
  Local Notation release := (drop_class_method model).
  Local Notation invoke := (apply_class_method model).
  Local Notation missing := (λ x k, reject (subscript_error model NoClassMethod x k)).
  Local Notation spec := (item_call_spec runtime hold hold hold).

  Definition class_getitem_spec (read : binding Σ O (api_result (option O) E)) :=
    (□ ∀ x w, hold x -∗ runtime w None -∗
      run_effect runtime read x (lookup x) w
        (λ out _, hold x ∗ success_refs (accepted_ref hold) out))%I.

  Variable call fail : op.
  Variable drop : binding Σ O unit.
  Definition resolve_binding (a : args) : binding Σ (option O) result.
  Proof.
    refine {| run := λ found Φ, match found with
      | None => run fail a Φ
      | Some obj => if disabled obj then run drop obj (λ _, run fail a Φ)
        else run (cleanup_binding (reindex_binding call (λ f, (f,a.2))) drop) obj Φ
      end |}.
    iIntros ([obj|] Φ Ψ) "H Hk"; last by iApply (run_wand with "H Hk").
    simpl. destruct (disabled obj).
    - iApply (run_wand with "H"). iIntros (u) "H". by iApply (run_wand with "H Hk").
    - by iApply (run_wand (cleanup_binding (reindex_binding call (λ f, (f,a.2))) drop)
        obj with "H Hk").
  Defined.

  Definition class_binding (read : binding Σ O (api_result (option O) E)) : op := dependent_binding (λ a,
    chain_binding (reindex_binding read fst) (resolve_binding a)).

  Lemma resolve_method x k found w :
    spec invoke call -∗ spec missing fail -∗ drop_value_spec runtime hold release drop -∗
    hold x -∗ hold k -∗ accepted_ref hold found -∗ runtime w None -∗
    run_effect runtime (resolve_binding (x,k)) found (resolve x k found) w
      (λ out _, hold x ∗ hold k ∗ refs out).
  Proof.
    iIntros "#Hcall #Hfail #Hdrop Hx Hk Hfound Hw". destruct found as [obj|]; last first.
    { by iApply ("Hfail" with "Hx Hk Hw"). }
    rewrite /run_effect /class_resolution /resolve_binding /=. destruct (disabled obj).
    - iApply (run_wand drop with "(Hdrop Hfound Hw)"). iIntros (u) "H".
      iDestruct "H" as (mid Hrelease) "Hw".
      iApply (run_wand fail with "(Hfail Hx Hk Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Herror) "[Hrefs Hw]". iExists after. iFrame.
      iPureIntro. by exists mid.
    - iApply (run_cleanup runtime (reindex_binding call (λ f, (f,k))) drop obj (invoke obj k)
        release w (λ out _, hold obj ∗ hold k ∗ refs out)%I with "(Hcall Hfound Hk Hw)").
      iIntros (out mid _) "(Hobj & Hk & Hv) Hw".
      iApply (run_wand drop with "(Hdrop Hobj Hw)"). iIntros (u) "H".
      iDestruct "H" as (after Hrelease) "Hw". iExists after. by iFrame.
  Qed.

  Lemma implement_class_read read :
    class_getitem_spec read -∗ spec invoke call -∗ spec missing fail -∗
    drop_value_spec runtime hold release drop -∗
    spec (read_path model ClassRead) (class_binding read).
  Proof.
    iIntros "#Hread #Hcall #Hfail #Hdrop !>" (x k w) "Hx Hk Hw".
    iApply (run_chain runtime (reindex_binding read fst) (resolve_binding (x,k)) (x,k)
      (lookup x) (resolve x k) w
      (λ out _, hold k ∗ hold x ∗ success_refs (accepted_ref hold) out)%I
      with "[Hx Hk Hw] []").
    - iApply (run_effect_frame runtime read x (lookup x) w
        (λ out _, hold x ∗ success_refs (accepted_ref hold) out)%I with "Hk (Hread Hx Hw)").
    - iIntros (e mid _) "(Hk & Hx & _)". by iFrame.
    - iIntros (found mid _) "(Hk & Hx & Hfound) Hw".
      by iApply (resolve_method with "Hcall Hfail Hdrop Hx Hk Hfound Hw").
  Qed.
End ClassMethod.
