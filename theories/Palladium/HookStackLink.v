From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Lookup Interop
  CallStack CallExecution Participants.
From SnakeEyes.Iris Require Import Ownership Size Interop ItemCalls Effects Loan FilteredLookup.
From SnakeEyes.Palladium Require Import Language Binding StackWP ParticipantSum MemberRuns
  FlowBody FlowProgram DescriptorGraph DescriptorContract FallbackGraph FallbackHooks
  SavedGlobalModel GetterHeap GetterProgram HookStackGraph HookStackModel HookStackProgram
  HookStackLookup HookStackContract HookStackTyping.

Lemma hook_pair_live : fallback_live hooked_heap via_hooks tt.
Proof. apply (hooks_live hooked_attrs 26). intros. by exists (global_plain [15;31]). Qed.

Section Link.
  Context `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state hook_state nat)}.
  Variable accept : bool.
  Variable γ : object_names.
  Variable δ : gname.
  Local Notation host := (hooked_host accept).
  Local Notation p := (hooked_stack accept).
  Local Notation m := (hooked_semantics accept).
  Local Notation runtime := (physical δ (graph_runtime hooked_heap γ id (hook_extra γ))).
  Local Notation hold := (root γ).
  Local Notation entry := (stack_call p δ).
  Local Notation outer := (python_member hook_dispatch host hooked_native).
  Local Notation read := (nested_member (direct_slot accept) outer).
  Local Notation hook := (nested_member (routed_slot accept) outer).

  Theorem linked_hooks : ⊢ call_spec m runtime hold entry.
  Proof.
    iApply (link_graph_host hook_dispatch host 31 γ hooked_heap (hook_extra γ) δ hook_unary).
    - intros w. by exists (global_plain []).
    - by iIntros (w) "$".
    - iIntros "!>" ([key|[old|[[]|[]]]]) "#Hcalls".
      + iApply (flow_open hooked_api no_bits access_bodies host (read_frame_slot accept)
          hook_dispatch hooked_native key γ hooked_heap (hook_extra γ) δ with "Hcalls").
        intros. by eapply hook_ready.
      + iApply (flow_open hooked_api no_bits backup_body host (backup_frame_slot accept)
          hook_dispatch hooked_native old γ hooked_heap (hook_extra γ) δ with "Hcalls").
        intros. by eapply backup_ready.
      + have Herr : ∀ w, live (hooked_heap w) 31 ∧ live (hooked_heap w) 15
          by intros w; split; exists (global_plain []).
        iApply (descriptor_body hooked_attrs 31 15 hooked_getters Herr
          p read γ (hook_extra γ) δ with "Hcalls").
        by iIntros (w e _) "$".
      + iApply (graph_fallback_body via_hooks tt γ hooked_heap (hook_extra γ) hook_pair_live
          (catches_hook accept) clear_hook p hook δ with "[] Hcalls").
        iApply hook_release.
  Qed.

  Definition hooked_read_spec := hook_query accept runtime hold entry.

  Lemma routed_service : ⊢ hooked_read_spec 3.
  Proof.
    iApply (hook_query_from_calls _ _ _ _ _ (or_introl eq_refl)).
    iApply linked_hooks.
  Qed.

  Theorem routed_dynamic : ⊢ hooked_read_spec 22.
  Proof.
    iApply (hook_query_from_calls _ _ _ _ _ (or_intror eq_refl)).
    iApply linked_hooks.
  Qed.

  (* The unguarded theorem covers malformed names too. Restricting to
     Unicode arguments recovers the existing attribute contract. *)
  Corollary dynamic_attributes unicode :
    ⊢ strong_get_spec (hooked_model accept (hooked_calls accept)) Attribute
       (registered_state runtime hold 22) unicode (pair_loan hold hold) hold
       (registered_pair 22 entry).
  Proof.
    iApply hook_query_attributes. iApply routed_dynamic.
  Qed.
End Link.
