From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Calls Lookup HookOverride RetainedHook
  Interop CallStack CallExecution.
From SnakeEyes.Palladium Require Import ExpressionEffects ExpressionHook ExpressionHookOwnership
  ExpressionHookSafety StackRuns StackCallbacks StackCallbackGraph StackCallbackSafety.
From SnakeEyes.CAPI Require Import Unary Reference Calls CFunctions.
From SnakeEyes.Examples.CFunctions Require Import Code Proof.

(* Relate every completed C call to an execution of the explicit
   stack starting at the outer Python caller. The binding still
   receives the real C value and preserves the caller's loan. *)
Section Match.
  Context `{!refinedcG Σ} {W Id E Frame Native C K : Type}.
  Variable machine : procedures W Id E Frame Native C K.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> Id -> iProp Σ.
  Local Notation ref := (reference owned).
  Local Notation null := (val_of_loc NULL_loc).
  Local Notation entry action := (callback_api runtime owned owned
    (λ _ _, True) (λ _ _, NULL_loc) (λ _ x, action x)).

  Lemma wp_matches_stack (action : Id -> effect W Id E) fn p x f xs w
      (post : api_result Id E -> W -> Prop) :
    (∀ r after, action x w r after ->
      call (stack_semantics machine) f xs w r after ∧ post r after) ->
    entry action fn -∗ ref p x -∗ runtime w None -∗
    WP callback_call fn (null,p) {{ v, ref p x ∗ object_post runtime owned
      (λ r after, stack_terminates machine (Dispatching f xs []) (w,None) r after ∧ post r after)%type v }}.
  Proof.
    iIntros (Hmatch) "Hfn Hp Hw".
    iPoseProof (wp_invoke runtime owned owned (λ _ _, True) (λ _ _, NULL_loc)
      (λ _ y, action y) fn null p None x w with "Hfn Hp Hw") as "H".
    { apply val_to_of_loc. }
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (r after Ha) "Hout". iExists r, after. iFrame "Hout".
    iPureIntro. rewrite call_termination. by apply Hmatch.
  Qed.
End Match.

Local Open Scope nat_scope.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable runtime : hook_world -> option nat -> iProp Σ.
  Variable owned : loc -> nat -> iProp Σ.
  Local Notation ref := (reference owned).
  Local Notation null := (val_of_loc NULL_loc).
  Variable model : lookup_model hook_world nat unit.
  Local Notation machine := (callback_program model).
  Local Notation m := (callback_semantics model).
  Local Notation trace xs := (stack_terminates machine (Dispatching 13 xs []) (hook_start,None)).
  Variable expected : api_result nat unit.
  Variable final : hook_world.
  Hypothesis Hlookup : reader_update (Σ:=field_resources) model expected final.

  Theorem wp_stack_echo fn retain p x :
    live (field_heap hook_start) x ->
    fntbl_entry fn (impl_client_echo retain) -∗
    incref_spec runtime owned owned retain -∗
    ref p x -∗ runtime hook_start None -∗
    ⌜callback_safe model 13 [15;x]⌝ ∗
    WP callback_call fn (null,p) {{ v, ref p x ∗ object_post runtime owned
      (λ r after, trace [15;x] r after ∧ r = Returned x ∧ after = hook_start)%type v }}.
  Proof.
    iIntros (Hx) "Hfn Hinc Hp Hw".
    iSplit; first by iPureIntro; apply (echo_stack_verified _ _ _ Hlookup x Hx).
    iApply (wp_matches_stack machine runtime owned succeed fn p x 13 [15;x] hook_start
      (λ r after, r = Returned x ∧ after = hook_start) with "[Hfn Hinc] Hp Hw").
    - intros r after Hr. split; last done. by apply stack_echo_call.
    - by iApply (wp_echo with "Hfn Hinc").
  Qed.

  Variable public : call_model hook_world nat nat.
  Local Notation result := (name_exception (λ _ : unit, 7) expected).

  (* A one-way obligation at the selected callback is sufficient.
     Additional failures of an implementation must be represented
     explicitly in the stack to prove this premise. *)
  Theorem wp_stack_relay fn api p :
    (∀ r after, apply_call public 11 None None hook_start r after ->
      call m 11 [] hook_start r after) ->
    fntbl_entry fn (impl_client_relay api) -∗
    ▷ noargs_spec public runtime ref owned api -∗
    ref p 11 -∗ runtime hook_start None -∗
    ⌜callback_safe model 13 [10;11]⌝ ∗
    WP callback_call fn (null,p) {{ v, ref p 11 ∗ object_post runtime owned
      (λ r after, trace [10;11] r after ∧ r = result ∧ after = final)%type v }}.
  Proof.
    iIntros (Hpublic) "Hfn Hapi Hp Hw".
    destruct (relay_stack_verified _ _ _ Hlookup) as [Hsafe Htrace]. iSplit; first done.
    iApply (wp_matches_stack machine runtime owned (λ x, apply_call public x None None)
      fn p 11 13 [10;11] hook_start (λ r after, r = result ∧ after = final)
      with "[Hfn Hapi] Hp Hw").
    - intros r after Hr. apply Hpublic in Hr.
      have Hrun : call m 13 [10;11] hook_start r after.
      { apply stack_relay_call. apply (run_reader_frame model 11). exact Hr. }
      split; first done. apply Htrace. by apply call_termination.
    - by iApply (wp_relay with "Hfn Hapi").
  Qed.
End Clients.
