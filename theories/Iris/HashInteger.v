From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Ssize Integer Number Integral MethodIndex HashInteger.
From SnakeEyes.Iris Require Import Contract Effects Methods Publication LengthConversion MethodIndex.
Require SnakeEyes.Iris.Integer.

Section Hashing.
  Context {Σ : gFunctors} {W O E : Type} {maximum : Z}.
  Variable domain : hash_domain maximum.
  Variable model : hash_validation W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation result := (api_result (hash_value maximum) E).
  Local Notation narrow := (binding Σ O (api_result (py_ssize_t maximum) E)).
  Local Notation integer := (binding Σ O (hash_value maximum)).
  Local Notation payload := (hash_payload model).

  Definition read_spec (read : binding Σ O (option Z)) : iProp Σ :=
    (□ ∀ obj w, hold obj -∗ runtime w None -∗ run read obj (λ n,
       ⌜n = payload w obj⌝ ∗ hold obj ∗ runtime w None))%I.

  Definition payload_binding (observe : binding Σ O integer_view) : binding Σ O (option Z).
  Proof.
    refine {| run := λ obj Φ, run observe obj (λ seen, Φ (match seen with
      | NotInteger => None | ExactValue n | SubclassValue n => Some n end)) |}.
    iIntros (obj Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (seen) "H". by iApply "Hk".
  Defined.

  Lemma read_index_payload (protocol : index_protocol W O E) observe :
    (forall w x, payload w x = integer_payload (numbers protocol) w x) ->
    integer_view_spec runtime hold protocol observe -∗ read_spec (payload_binding observe).
  Proof.
    intros Hagree. iIntros "#Hread !>" (obj w) "Ho Hw".
    iApply (run_wand observe with "(Hread Ho Hw)"). iIntros (seen) "(%Hseen & $ & $)".
    iPureIntro. rewrite Hagree. symmetry. destruct seen; [done|exact (proj1 Hseen)|exact (proj1 Hseen)].
  Qed.

  Definition builtin_spec (entry : integer) : iProp Σ :=
    (□ ∀ obj n w, ⌜payload w obj = Some n⌝ -∗ hold obj -∗ runtime w None -∗
      run entry obj (λ h, ⌜h = integer_hash domain n⌝ ∗ hold obj ∗ runtime w None))%I.

  Definition builtin_binding (read : binding Σ O (option Z)) : integer.
  Proof.
    refine {| run := λ x Φ, run read x (λ value, match value with
      | Some n => Φ (integer_hash domain n)
      | None => False%I
      end) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([n|]) "H"; [by iApply "Hk"|done].
  Defined.

  Lemma implement_builtin read :
    read_spec read -∗ builtin_spec (builtin_binding read).
  Proof.
    iIntros "#Hread !>" (obj n w Hn) "Ho Hw".
    iApply (run_wand read with "(Hread Ho Hw)"). iIntros (x) "(-> & Ho & Hw)".
    rewrite Hn. by iFrame.
  Qed.

  Definition clear_spec (clear : binding Σ unit unit) : iProp Σ :=
    (□ ∀ e w, runtime w (Some e) -∗ run clear tt (λ _,
      ∃ after, ⌜clear_cast model e w after⌝ ∗ runtime after None))%I.

  Definition cast_binding (cast : narrow) (clear : binding Σ unit unit)
      (builtin : integer) : binding Σ O result.
  Proof.
    refine {| run := λ obj Φ, run cast obj (λ out, match out with
      | Returned size => Φ (Returned (remap domain size))
      | Raised _ => run clear tt (λ _, run builtin obj (λ h, Φ (Returned h)))
      end) |}.
    iIntros (obj Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([size|e]) "H"; first by iApply "Hk".
    iApply (run_wand with "H"). iIntros (_) "H".
    iApply (run_wand with "H"). iIntros (h) "H". by iApply "Hk".
  Defined.

  Definition cast_spec (entry : binding Σ O result) : iProp Σ :=
    (□ ∀ obj n w, ⌜payload w obj = Some n⌝ -∗ hold obj -∗ runtime w None -∗
      run_effect runtime entry obj (cast_hash domain model obj n) w (λ _ _, hold obj))%I.

  (* The second read uses the built-in integer hash even for a strict
     subclass. Clearing the conversion exception must preserve its value. *)
  Definition keeps_integer :=
    forall obj n w why e mid after, payload w obj = Some n ->
      as_ssize maximum (Some n) = Raised why ->
      cast_failure model why w e mid -> clear_cast model e mid after ->
      payload after obj = Some n.

  Lemma implement_cast cast clear builtin :
    keeps_integer ->
    Iris.Integer.as_ssize_spec maximum payload (cast_failure model) runtime (logical_handle hold) cast -∗
    clear_spec clear -∗ builtin_spec builtin -∗ cast_spec (cast_binding cast clear builtin).
  Proof.
    intros Hkeep. iIntros "#Hcast #Hclear #Hbuiltin !>" (obj n w Hn) "Ho Hw".
    iApply (run_wand cast with "(Hcast [Ho] Hw)"); first by iFrame.
    iIntros (out) "H". iDestruct "H" as (mid Hcast) "[[_ Ho] Hw]".
    rewrite /Iris.Integer.convert Hn in Hcast.
    rewrite /cast_hash. destruct (as_ssize maximum (Some n)) as [size|why] eqn:Hsize.
    - destruct Hcast as [-> ->]. iExists w. by iFrame.
    - destruct Hcast as (e & -> & Hfailure).
      iApply (run_wand clear with "(Hclear Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hclear) "Hw".
      pose proof (Hkeep _ _ _ _ _ _ _ Hn Hsize Hfailure Hclear) as Hpayload.
      iApply (run_wand builtin with "(Hbuiltin [//] Ho Hw)").
      iIntros (h) "(-> & Ho & Hw)". iExists after. iFrame. iPureIntro. by exists e,mid.
  Qed.

  Definition invalid_spec (bad : binding Σ unit result) : iProp Σ :=
    (□ ∀ w, runtime w None -∗ run_effect runtime bad tt
      (reject (hash_type_error model)) w (λ _ _, emp))%I.

  Definition finish_binding (read : binding Σ O (option Z)) (cast : binding Σ O result)
      (drop : binding Σ O unit) (bad : binding Σ unit result) : binding Σ O result.
  Proof.
    refine {| run := λ obj Φ, run read obj (λ value, match value with
      | Some _ => run (cleanup_binding cast drop) obj Φ
      | None => run drop obj (λ _, run bad tt Φ)
      end) |}.
    iIntros (obj Φ Ψ) "H Hk". iApply (run_wand read with "H"). iIntros ([n|]) "H".
    - by iApply (run_wand with "H Hk").
    - iApply (run_wand drop with "H"). iIntros (_) "H". by iApply (run_wand with "H Hk").
  Defined.

  Definition finish_spec (entry : binding Σ O result) : iProp Σ :=
    (□ ∀ obj w, hold obj -∗ runtime w None -∗
      run_effect runtime entry obj (finish_hash domain model obj) w (λ _ _, emp))%I.

  (* For a wrong return type the object is released before reporting
     the type error. No conversion through __index__ occurs. *)
  Lemma implement_finish read cast drop bad :
    read_spec read -∗ cast_spec cast -∗
    drop_value_spec runtime hold (release_hash model) drop -∗ invalid_spec bad -∗
    finish_spec (finish_binding read cast drop bad).
  Proof.
    iIntros "#Hread #Hcast #Hdrop #Hbad !>" (obj w) "Ho Hw".
    iApply (run_wand read with "(Hread Ho Hw)"). iIntros (x) "(-> & Ho & Hw)".
    rewrite /run_effect /finish_hash. destruct (payload w obj) as [n|] eqn:Hn.
    - iApply (run_cleanup with "(Hcast [//] Ho Hw)").
      iIntros (out mid _) "Ho Hw".
      iApply (run_wand drop with "(Hdrop Ho Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hdrop) "Hw". iExists after. by iFrame.
    - iApply (run_wand drop with "(Hdrop Ho Hw)"). iIntros (_) "H".
      iDestruct "H" as (mid Hdrop) "Hw".
      iApply (run_wand bad with "(Hbad Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Hbad) "[_ Hw]". iExists after. iFrame. iPureIntro. by exists mid.
  Qed.
End Hashing.
