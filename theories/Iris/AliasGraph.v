From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing Methods VectorArguments VectorCall
  VectorCases ArgumentAliases.
From SnakeEyes.Iris Require Import Ownership Methods RootList Tracing TracingUpdates MethodGraph
  VectorCases.

Definition with_alias (c : alias_call) (rs : gmultiset nat) :=
  match alias_result c with Returned x => rs ⊎ {[+ x +]} | Raised _ => rs end.

Section Callback.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Local Notation graph := (tracing_state γ).
  Implicit Types (rs : gmultiset nat).

  Definition retirement (c : alias_call) : iProp Σ :=
    match c with Initial _ => retired γ 5 | _ => emp end.

  (* When lookup fails the replaced descriptor is still gone. No
     temporary function reference was ever delivered to dispatch. *)
  Lemma failed_getter rs :
    5 ∉ rs -> graph (vm_graph false) rs ==∗
    graph (vm_graph true) rs ∗ retired γ 5.
  Proof.
    iIntros (H5) "Hs".
    iMod (traced_root _ _ _ 5 with "Hs") as "[Hs Hd]"; first by exists (vm_obj 7).
    iMod (traced_put_attribute _ _ _ 3 vm_getter run_name 4 with "Hs") as "Hs";
      [done|by exists (vm_obj 7)|].
    iMod (traced_last γ vm_swapped rs 5 (vm_obj 7) (eq_refl _) H5
      with "Hs Hd") as "[Hs Hr]".
    { rewrite vm_retirement. apply vm_closed. }
    iEval (rewrite vm_retirement) in "Hs". by iFrame.
  Qed.

  (* Return a fresh reference to the repeated receiver before dropping
     the temporary function. The frame stays intact throughout. *)
  Lemma finish_method rs :
    graph (vm_graph true) (rs ⊎ {[+ 4 +]}) -∗ root γ 4 -∗ list_roots γ [9;6;6] ==∗
    graph (vm_graph true) (rs ⊎ {[+ 6 +]}) ∗ list_roots γ [9;6;6] ∗ root γ 6.
  Proof.
    iIntros "[Hs Hr] Hf Hargs".
    iMod (retain_list_member _ _ _ _ 6 with "Hs Hargs") as "(Hs & Hargs & Hx)";
      first by right; left.
    have Hswap : rs ⊎ {[+ 4 +]} ⊎ {[+ 6 +]} = rs ⊎ {[+ 6 +]} ⊎ {[+ 4 +]} by multiset_solver.
    iEval (rewrite Hswap) in "Hs". iFrame "Hargs Hx".
    iApply (traced_drop with "[Hs Hr] Hf"). by iFrame.
  Qed.

  Theorem update_alias c rs :
    5 ∉ rs ->
    graph (heap_of vm (initial_call c)) rs -∗ list_roots γ (vector_ids c) ==∗
    graph (heap_of vm (final_call c)) (with_alias c rs) ∗ list_roots γ (vector_ids c) ∗
      success_refs (root γ) (alias_result c) ∗ retirement c.
  Proof.
    iIntros (H5) "Hs Hargs". destruct c as [|[]|].
    - iDestruct "Hs" as "[Hs Hr]".
      iMod (retain_list_member _ _ _ _ 4 with "Hs Hargs") as "(Hs & Hargs & Hx)";
        first by left.
      iFrame "Hargs". by iFrame.
    - iMod (traced_getter γ rs H5 with "Hs") as "(Hs & Hf & Hd)".
      iMod (finish_method _ with "Hs Hf Hargs") as "(Hs & Hargs & Hx)". iFrame "Hargs". by iFrame.
    - iMod (failed_getter _ H5 with "Hs") as "[Hs Hd]". by iFrame.
    - iMod (traced_getter γ rs H5 with "Hs") as "(Hs & Hf & Hd)".
      iMod (traced_drop with "Hs Hf") as "Hs". by iFrame.
    - iMod (traced_root _ _ _ 4 with "Hs") as "[Hs Hf]"; first by exists (vm_obj 7).
      iMod (finish_method _ with "Hs Hf Hargs") as "(Hs & Hargs & Hx)". iFrame "Hargs". by iFrame.
  Qed.
End Callback.
