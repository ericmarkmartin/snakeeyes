From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Modules ImportCache
  CacheProgram CacheProfile.
From SnakeEyes.Iris Require Import Contract Effects Methods OperatorPhase Ownership
  LengthConversion CacheTable CacheRetirement RegisteredReply GraphTransition CountedTransition.

Section Storage.
  Context `{Countable Id, !objectsG Σ Id}.
  Context {S : Type} `{!ghost_varG Σ (S * option Id)}.
  Variable p : program S Id.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Local Notation W := (world S Id).
  Local Notation m := (profile p).
  Local Notation hold := (root γ).
  Local Notation state := (counted γ pool η).
  Local Notation current := (registered γ pool η).

  Definition opened (w : W) err := state w.1 (w.2 ⊎ {[+ mapping p w.1 +]}) err.

  Definition retain_step (_ : unit) s (err : option Id) := (mapping p s,s,err).
  Definition capture := counted_step γ pool η retain_step (λ _,None) Some.

  Definition dispose_step x s err := (tt,dispose p x err s,err).
  Definition drop := counted_step γ pool η dispose_step Some (λ _,None).

  Definition trim_step e s (err : option Id) := (tt,prune p e s,err).
  Definition trim_entry := counted_step γ pool η trim_step (λ _,None) (λ _,None).

  Lemma capture_ok :
    (∀ s, live pool (mapping p s)) -> ⊢ enter_spec m opened hold capture current.
  Proof.
    intros Hmap. iIntros "!>" (w) "Hw".
    iApply (run_counted γ pool η retain_step (λ _,None) Some tt w.1 w.2 None _
      with "Hw []"); [done|by apply Hmap|done|].
    iIntros "Hw Hd". iSplit; first done. by iFrame.
  Qed.

  Lemma drop_ok :
    ⊢ drop_value_spec current hold (release_value (module_ops m)) drop.
  Proof.
    iIntros "!>" (x err w) "Hx Hw".
    iDestruct (pending_live γ pool η w.1 w.2 err with "Hw") as %He.
    iApply (run_counted γ pool η dispose_step Some (λ _,None) x w.1 w.2 err _
      with "Hw Hx"); [done|done|].
    iIntros "Hw _". iExists (released p x err w). iSplit; first done. iExact "Hw".
  Qed.

  Lemma trim_ok : ⊢ trim_spec m current trim_entry.
  Proof.
    iIntros "!>" (e w) "Hw".
    iDestruct (pending_live γ pool η w.1 w.2 (Some e) with "Hw") as %He.
    iApply (run_counted γ pool η trim_step (λ _,None) (λ _,None) e w.1 w.2 (Some e) _
      with "Hw []"); [done|done|done|].
    iIntros "Hw _". iExists (trimmed p e w). iSplit; first done. iExact "Hw".
  Qed.

  Definition lookup b := answer γ pool η id (query p b).

  Lemma route_ok b :
    ready pool id (query p b) ->
    ⊢ route_open m opened hold current b (λ d name, item_query p b (d,name)) (lookup b).
  Proof.
    intros Hr. iIntros "!>" (name w _) "Hd Hname Hw".
    iApply (run_effect_frame with "[Hd Hname]"); first by iFrame.
    by iApply (run_answer γ pool η id (query p b) mapping_input
      (mapping p w.1,name) w (Hr _ w.1) with "Hw").
  Qed.
End Storage.
