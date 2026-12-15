From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import NativeSignals.
From SnakeEyes.Iris Require Import Contract.

Section Contracts.
  Context {Σ : gFunctors} {H V : Type}.
  Variable can_set : Z -> native_handler H -> bool -> Prop.
  Variable slot : Z -> Qp -> option (signal_action H) -> iProp Σ.
  Variable code : Z -> H -> iProp Σ.
  Variable number : V -> Z -> Prop.
  Variable reported : V -> option (native_handler H) -> Prop.
  Implicit Types (n : Z) (h : native_handler H) (v : V) (old : option (signal_action H)).

  (* Keep code valid for asynchronous delivery even after replacement.
     A previously observed address does not supply this permission. *)
  Definition handler_safe n h : iProp Σ :=
    match h with HandlerAddress fn => (□ code n fn)%I | _ => True%I end.

  Definition getsig_spec (entry : binding Σ V V) : iProp Σ :=
    (□ ∀ v n q old, ⌜number v n⌝ -∗ slot n q old -∗
      run entry v (λ z, ⌜reported z (read_handler old)⌝ ∗ slot n q old))%I.

  Definition setsig_spec (entry : binding Σ (V * native_handler H) V) : iProp Σ :=
    (□ ∀ v n old h, ⌜number v n⌝ -∗ handler_safe n h -∗ slot n 1 old -∗
      run entry (v,h) (λ z, ∃ out next, ⌜replace_handler can_set n old h out next⌝ ∗
        ⌜reported z out⌝ ∗ slot n 1 next))%I.

  Definition set_read_post n old h z : iProp Σ :=
    (∃ out next, ⌜replace_handler can_set n old h out next⌝ ∗
      ⌜reported z (read_handler next)⌝ ∗ slot n 1 next)%I.

  Lemma set_read_calls set get v n old h :
    number v n -> setsig_spec set -∗ getsig_spec get -∗ handler_safe n h -∗ slot n 1 old -∗
    run set (v,h) (λ _, run get v (set_read_post n old h)).
  Proof.
    iIntros (Hv) "#Hset #Hget Hsafe Hslot".
    iApply (run_wand with "(Hset [//] Hsafe Hslot)"). iIntros (u) "H".
    iDestruct "H" as (out next Hstep _) "Hslot".
    iApply (run_wand with "(Hget [//] Hslot)"). iIntros (z) "H".
    iExists out, next. iSplit; done.
  Qed.

  Lemma set_read_working n (old : signal_action H) h z :
    (forall ok, can_set n h ok -> ok = true) ->
    set_read_post n (Some old) h z -∗ ⌜reported z (Some h)⌝ ∗ slot n 1 (Some (installed h)).
  Proof.
    iIntros (Hworks) "H". iDestruct "H" as (out next Hstep Hz) "Hslot".
    destruct (set_read _ _ _ _ _ _ Hworks Hstep) as [-> Hnext].
    rewrite Hnext in Hz.
    destruct (successful_install _ _ _ _ _ _ Hstep) as [_ [-> _]]. iSplit; done.
  Qed.
End Contracts.

Section Storage.
  Context {H : Type} `{!ghost_mapG Σ Z (option (signal_action H))}.
  Implicit Types (γ : gname) (m : gmap Z (option (signal_action H))) (n : Z)
    (q : Qp) (old next : option (signal_action H)).

  Definition action_table γ m : iProp Σ := ghost_map_auth γ 1 m.
  Definition action_slot γ n q old : iProp Σ := (n ↪[γ]{#q} old)%I.

  Lemma initialize_actions m :
    ⊢ |==> ∃ γ, action_table γ m ∗ [∗ map] n ↦ old ∈ m, action_slot γ n 1 old.
  Proof. apply ghost_map_alloc. Qed.

  Lemma query_action γ m n q old :
    action_table γ m -∗ action_slot γ n q old -∗ ⌜m !! n = Some old⌝.
  Proof. apply ghost_map_lookup. Qed.

  Lemma update_action γ m n old next can_set h out :
    replace_handler can_set n old h out next ->
    action_table γ m -∗ action_slot γ n 1 old ==∗
    action_table γ (<[n := next]> m) ∗ action_slot γ n 1 next ∗
      ⌜out = None -> <[n := next]> m = m⌝.
  Proof.
    iIntros (Hstep) "Hm Hn". iDestruct (query_action with "Hm Hn") as %Hlookup.
    iMod (ghost_map_update next with "Hm Hn") as "[Hm Hn]". iModIntro. iFrame. iPureIntro.
    intros ->. have -> := failed_install _ _ _ _ _ Hstep. by apply insert_id.
  Qed.

  Lemma share_excludes_replacement γ n q old next :
    action_slot γ n q old -∗ action_slot γ n 1 next -∗ False.
  Proof. iIntros "Hq Hfull". iDestruct (ghost_map_elem_ne with "Hfull Hq") as %Hbad. done. Qed.
End Storage.
