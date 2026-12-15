From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Number Collections SequenceStorage
  DictStorage SetStorage LinearSet SetFactory SetFamily.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles GraphIndicator GraphRoots
  Realization RealizeOwned ObjectCall SetStorage SetState Collections.
From SnakeEyes.Runtime Require Import Length ContainerSize TemporarySize SetCount FactoryMeasure.
From SnakeEyes.Iris Require Import SequenceStorage DictStorage Reference Temporary ContainerSize
  TemporarySize SetFactory SetCount.

Section Measure.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id)}.
  Variable γ : object_names.
  Variable η κ ζ : gname.
  Variable classes : set_classes Id.
  Variable target : Id.
  Local Notation state := (set_world Id).
  Local Notation store := (set_store γ η κ ζ).
  Local Notation fact := (set_fact γ ζ target 1).
  Local Notation hold := (root γ).
  Local Notation own := (graph_handle γ).
  Local Notation given w := (prepared classes target w).
  Local Notation created w frozen := (allocate classes target w frozen).
  Implicit Types (w : state) (frozen : bool) (err : option Id).
  Context `{!ghost_varG Σ (option Id)}.
  Variable δ : gname.
  Variable memory_error : Id.
  Local Notation vacant := (reservation γ η κ ζ classes target δ memory_error).
  Local Notation installed := (set_runtime γ η κ ζ δ target memory_error).
  Local Notation runtime := (factory_runtime γ η κ ζ classes target δ memory_error).
  Variable base : collection_model state Id Id.
  Variable maximum : Z.
  Local Notation view := (sizes maximum (Id := Id)).
  Local Notation model := (factory classes target memory_error base).
  Local Notation source frozen := (set_call model frozen).
  Local Notation release := (λ (_ : Id) (_ : option Id) (before after : state), after = before).
  Local Notation tested := (λ _ : Id, emp%I).
  Local Notation denotes := (@eq (option Id)).
  Local Notation constructor frozen := (make γ η κ ζ classes target δ memory_error frozen).
  Local Notation read := (size γ η κ ζ maximum).
  Local Notation drop := (graph_drop γ).

  (* Factoring out the underlying heap keeps ordinary reads and
     reference releases uniform before and after allocation. *)
  Definition state_token w :=
    (⌜given w⌝ ∨ ∃ h p, fact h p)%I.
  Lemma factory_storage w err :
    runtime w err ⊣⊢ (∃ rs, store w rs ∗ hold memory_error ∗
      state_token w ∗ error_slot γ δ err)%I.
  Proof.
    rewrite /factory_runtime /reservation /state_token state_storage. iSplit.
    - iIntros "[[%Hready H]|H]".
      + iDestruct "H" as (rs) "(Hs & He & Herr)". iExists rs. iFrame. by iLeft.
      + iDestruct "H" as (rs h p) "(Hs & Hf & He & Herr)".
        iExists rs. iFrame "Hs He Herr". iRight. by iExists h,p.
    - iDestruct 1 as (rs) "(Hs & He & Htoken & Herr)".
      iDestruct "Htoken" as "[%Hready|Hf]".
      + iLeft. iSplit; first done. iExists rs. by iFrame.
      + iRight. iDestruct "Hf" as (h p) "Hf". iExists rs,h,p. by iFrame.
  Qed.

  Lemma factory_size :
    ⊢ container_size_spec view runtime own SetEntries read.
  Proof.
    iIntros "!>" (p x w n Hcount) "[-> Hx] Hw".
    iEval (rewrite factory_storage) in "Hw". iDestruct "Hw" as (rs) "[Hs Hrest]".
    iApply (run_size γ η κ ζ maximum _ _ _ _ _ Hcount with "Hs"). iIntros "Hs".
    iSplit; first done. iSplitL "Hx"; first by iFrame.
    rewrite factory_storage. iExists rs. by iFrame.
  Qed.

  Lemma factory_release :
    ⊢ release_spec runtime denotes own release drop.
  Proof.
    iIntros "!>" (v obj w err) "Href Hw".
    iDestruct (reference_exact with "Href") as "[-> Hx]".
    destruct obj as [x|]; last by iExists w; iFrame.
    iEval (rewrite factory_storage) in "Hw".
    iDestruct "Hw" as (rs) "[[[[Hseq [Hs Hp]] Hdict] Hsets] Hrest]".
    iApply (run_drop _ _ _ _ _ with "Hs Hx"). iIntros "Hs".
    iExists w. iSplit; first done. rewrite factory_storage.
    iExists _. rewrite /set_store /dictionary_store /sequence_store. by iFrame.
  Qed.

  Lemma measure_factory {A I : Type} (argument : A -> I -> iProp Σ)
      (first : I -> effect state Id Id) (entry : binding Σ A (option Id)) p input w :
    sized view SetEntries (first input) w -> realizable entry ->
    unary_spec runtime argument first (owned_binding denotes own entry) -∗
    argument p input -∗ runtime w None ==∗
    ∃ out after, ⌜temporary_size view SetEntries release (first input) w out after⌝ ∗
      argument p input ∗ runtime after (pending out).
  Proof.
    iIntros (Hchecked Hreal) "Hentry Hp Hw".
    iMod (perform_measured view SetEntries runtime argument own own denotes tested release
      first entry read drop p input w Hchecked Hreal (realize_size γ η κ ζ maximum)
      (realize_drop γ) with "Hentry [] [] [] Hp Hw") as (out) "H".
    - iApply factory_size.
    - iApply factory_release.
    - iIntros "!>" (h x) "Hx". iFrame. by auto.
    - iModIntro. by iExists out.
  Qed.

  Lemma run_measured_null w frozen :
    sized view SetEntries (source frozen None) w ->
    runtime w None ==∗
    ∃ out after, ⌜temporary_size view SetEntries release (source frozen None) w out after⌝ ∗
      runtime after (pending out).
  Proof.
    iIntros (Hchecked) "Hw".
    iMod (measure_factory null_input (source frozen) (constructor frozen) None None w Hchecked
      (realize_make γ η κ ζ classes target δ memory_error frozen)
      with "[] [] Hw") as (out after Hstep) "[_ Hw]".
    - iApply constructor_correct.
    - done.
    - iModIntro. iExists out,after. by iFrame.
  Qed.

  (* The release consumes the returned root. This deferred-collection
     profile still has an occupied slot on a subsequent request. *)
  Lemma measure_then_retry w frozen (again : bool) :
    (0 <= maximum)%Z ->
    vacant w None ==∗
    ∃ n : length_value maximum, ⌜length_Z n = 0%Z⌝ ∗
      installed (created w frozen) (Some memory_error).
  Proof.
    iIntros (Hmax) "Hv". iDestruct (bi.sep_elim_l with "Hv") as %Hgiven.
    destruct (measure_fresh classes target memory_error base maximum release w frozen
      (created w frozen) Hmax Hgiven ltac:(done)) as [Hchecked [n [Hn Hexact]]].
    iMod (run_measured_null w frozen Hchecked with "[Hv]") as (out mid Hstep) "Hw".
    { by iLeft. }
    apply Hexact in Hstep as [-> ->].
    have Hused := allocated_used classes target w frozen.
    destruct (measure_exhausted classes target memory_error base maximum release
      _ again Hused) as [Hnext Herror].
    iMod (run_measured_null _ again Hnext with "Hw") as (error after Hstep) "Hw".
    apply Herror in Hstep as [-> ->].
    iModIntro. iExists n. iSplit; first done.
    by iEval (rewrite (allocated_runtime _ _ _ _ _ _ _ _ _ _ Hused)) in "Hw".
  Qed.
End Measure.
