From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Attributes Interop
  CallStack Participants CallExecution.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods ItemCalls Attributes Interop.
From SnakeEyes.Palladium Require Import ParticipantSum TailService DescriptorPlan.

Section Pairs.
  Context {Σ : gFunctors} {W Id E Frame Native : Type}.
  Variable m : call_semantics W Id E Frame Native.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable service : Id.
  Variable entry : binding Σ (Id * list Id) (api_result Id E).

  (* Keep the registered service root with the runtime. Clients lend
     one independent occurrence for each evaluated operand. *)
  Definition registered_state w err := (hold service ∗ runtime w err)%I.
  Definition registered_pair : binding Σ (Id * Id) (api_result Id E) :=
    reindex_binding entry (λ pair, (service,[pair.1;pair.2])).

  Theorem pair_service (action : Id -> Id -> effect W Id E) :
    (∀ x key w r t, call m service [x;key] w r t -> action x key w r t) ->
    call_spec m runtime hold entry -∗
    item_call_spec registered_state hold hold hold action registered_pair.
  Proof.
    intros Hact. iIntros "#Hentry !>" (x key w) "Hx Hkey [Hs Hw]".
    iPoseProof ("Hentry" $! service ([x;key]) w with "Hs [Hx Hkey] Hw") as "Hcall".
    { rewrite /positional_refs !big_sepL_cons. by iFrame. }
    iApply (run_wand entry with "Hcall"). iIntros (out) "H".
    iDestruct "H" as (after Hcall) "((Hs & Hargs & Hresult) & Hw)".
    iEval (rewrite /positional_refs !big_sepL_cons) in "Hargs".
    iDestruct "Hargs" as "(Hx & Hkey & _)". iExists after.
    iSplit; first by iPureIntro; apply Hact. by iFrame.
  Qed.
End Pairs.

Definition identity_receiver {Σ : gFunctors} {Id} (hold : Id -> iProp Σ) p x :=
  (⌜p = x⌝ ∗ hold x)%I.

Section Read.
  Context {Σ : gFunctors} {W Slot : Type} `{Countable Id}.
  Variable model : attribute_model W Id Slot Id.
  Variable runtime : W -> option Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.

  (* The shared read rule observes the result identity. Keep the
     stronger item_call_spec when a client will use the result root. *)
  Lemma read_view read :
    item_call_spec runtime hold hold hold (generic_get model) read -∗
    read_spec model runtime (identity_receiver hold) read.
  Proof.
    iIntros "#Hread !>" (p q x name w) "[-> Hx] [-> Hname] Hw".
    iApply (run_wand with "(Hread Hx Hname Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hget) "((Hx & Hname & _) & Hw)".
    iFrame "Hx Hname". iSplit; first done. iSplit; first done.
    iExists after. by iFrame.
  Qed.
End Read.

Section Linked.
  Context {Σ : gFunctors} {W Frame Native C K : Type} `{Countable Id}.
  Variable model : attribute_model W Id Id Id.
  Variable invalid missing : Id.
  Variable p : procedures W Id Id Frame Native C K.
  Local Notation plan := (descriptor_plan model invalid missing).
  Variable member : participant_embedding (tail_service plan) (program_part p).
  Local Notation m := (stack_semantics p).
  Local Notation attrs := (descriptor_runtime model invalid missing (call m)).
  Variable runtime : W -> option Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable service : Id.
  Variable entry : binding Σ (Id * list Id) (api_result Id Id).

  Theorem descriptor_read :
    (∀ x name w, select p service [x;name] w = member_label member tt) ->
    call_spec m runtime hold entry -∗
    item_call_spec (registered_state runtime hold service) hold hold hold
      (generic_get attrs) (registered_pair service entry).
  Proof.
    intros Hselect. apply (pair_service m runtime hold service entry).
    intros x name w r t.
    by apply (descriptor_entry model invalid missing p member service x name w r t).
  Qed.
End Linked.
