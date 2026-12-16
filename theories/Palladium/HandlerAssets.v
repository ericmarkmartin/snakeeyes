From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ExceptionStack.
From SnakeEyes.Iris Require Import Ownership Reference RootList ExceptionStack.

(* Each occupied scope contributes a root, even when several scopes
   refer to the same exception instance. Empty slots are skipped when
   collecting roots but retained by the frame tickets. *)
Definition handled_ids {Id} (s : handler_stack Id) : list Id :=
  omap id (handler_slots s).

Section Resources.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id)}.
  Variable γ : object_names.
  Implicit Types (s : handler_stack Id) (η : gname) (heap : object_heap Id).
  Local Notation handled s := ([∗ list] slot ∈ handler_slots s, indicator_root γ id slot)%I.
  Local Notation state := (graph_state γ id).

  Definition scope_assets η s := (handler_control η s ∗ handled s)%I.

  Lemma scope_refs s :
    handled s ⊣⊢ list_roots γ (handled_ids s).
  Proof.
    rewrite /handled_ids. induction (handler_slots s) as [|[e|] slots IH]; first done.
    - rewrite big_sepL_cons /= list_roots_cons. by rewrite IH.
    - rewrite big_sepL_cons /=. by rewrite IH left_id.
  Qed.

  (* Bootstrap the caller's stack without granting permission to pop
     its frames. A freshly entered handler gets its own pop ticket. *)
  Lemma scope_control s : ⊢ |==> ∃ η, handler_control η s.
  Proof.
    destruct s as [local outer]. induction outer as [|previous parents IH] in local |- *.
    - iMod new_control as (η) "H". iMod (edit_control _ _ local with "H") as "H".
      by iExists η.
    - iMod (IH previous) as (η) "H". iMod (push_control _ _ local with "H") as "[H _]".
      by iExists η.
  Qed.

  Lemma enter_scope η heap s e :
    state heap (Some e) -∗ scope_assets η s ==∗
    state heap None ∗ scope_assets η (push_frame (Some e) s) ∗ frame_ticket η s ∗ root γ e.
  Proof.
    iIntros "Hg Hscope".
    iMod (enter_handler γ id η heap s e with "[$Hg $Hscope]") as "[Hthread $]".
    iMod (copy_handled with "Hthread") as "[[Hg Hscope] Hr]". iModIntro. iFrame "Hg Hscope". done.
  Qed.

  (* Restore the saved scope after a normal or exceptional callback.
     The call loan and handled root are distinct from a returned root
     or a newly pending root, including when the identities coincide. *)
  Lemma exit_scope η heap s e err :
    state heap err -∗ scope_assets η (push_frame (Some e) s) -∗ frame_ticket η s -∗
    root γ e ==∗ state heap err ∗ scope_assets η s.
  Proof.
    iIntros "Hg Hscope Hsaved Hr".
    iMod (pop_handler γ id η heap s err (Some e) with "[$Hg $Hscope] Hsaved")
      as "[Hthread Hlocal]".
    iMod (release_exception_ref _ _ _ _ _ _ (Some e) with "Hthread Hlocal") as "Hthread".
    iMod (release_exception_ref _ _ _ _ _ _ (Some e) with "Hthread Hr") as "Hthread".
    by iModIntro.
  Qed.
End Resources.
