From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods DirectMethod.
From SnakeEyes.Iris Require Import Contract Effects Methods RootedOperation
  Realization StorageRead.

Section Selection.
  Context {Σ : gFunctors} {W Slot E : Type} `{Countable Id}.
  Variable m : method_model W Id Slot E.
  Variable key : list Z.
  Variable missing : Id -> W -> E -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation lookup := (find_special (method_attrs m) key).
  Local Notation result := (api_result Id E).
  Local Notation operation := (rooted_operation runtime hold).

  Variable body : Id -> binding Σ Id result.
  Variable absent : binding Σ Id result.
  Definition select_function := storage_read runtime (λ w x, Some (lookup w x)).
  Definition function_entry : binding Σ Id result.
  Proof.
    refine {| run := λ x Φ, run select_function x (λ f,
      run (match f with Some fn => body fn | None => absent end) x Φ) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand select_function with "H").
    iIntros (f) "H". by iApply (run_wand with "H Hk").
  Defined.

  (* A selected implementation is responsible for keeping its code
     and any needed environment available across its own callbacks. *)
  Definition body_spec : iProp Σ :=
    (□ ∀ f x w, ⌜lookup w x = Some f⌝ -∗ hold x -∗ runtime w None -∗
      run_effect runtime (body f) x (call_function m f [x]) w
        (λ out _, hold x ∗ success_refs hold out))%I.

  Lemma implement_direct :
    direct_functions m key -> body_spec -∗ operation (λ x, reject (missing x)) absent -∗
    operation (special_call m key missing []) function_entry.
  Proof.
    iIntros (Hdirect) "#Hbody #Habsent !>". iIntros (x w) "Hx Hw".
    iApply (run_storage_read runtime (λ u y, Some (lookup u y)) w None x
      (lookup w x) with "Hw"); first done.
    iIntros "Hw". destruct (lookup w x) as [f|] eqn:Hlookup.
    - iApply (run_wand (body f) with "(Hbody [//] Hx Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Hstep) "[Hrefs Hw]". iExists after. iFrame.
      iPureIntro. by apply (use_function m key missing [] _ _ _ Hdirect Hlookup).
    - iApply (run_wand absent with "(Habsent Hx Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Hstep) "[Hrefs Hw]". iExists after. iFrame.
      iPureIntro. by apply (absent_function m key missing [] _ _ Hlookup).
  Qed.

  Lemma realize_direct :
    (forall f, realizable (body f)) -> realizable absent -> realizable function_entry.
  Proof.
    iIntros (Hbody Habsent x Φ) "H".
    iMod (realize_storage_read runtime (λ w x, Some (lookup w x)) x _ with "H") as ([f|]) "H".
    - by iApply (Hbody f x).
    - by iApply (Habsent x).
  Qed.
End Selection.
