From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack Interop CallStack.
From SnakeEyes.Iris Require Import Contract Effects Ownership Reference RootList Methods
  Size Interop ExceptionStack.
From SnakeEyes.Palladium Require Import Language Execution Binding Lockstep SequentialWP
  SequentialEmbedding StackWP RetryDispatch HandlerControl HandlerRuns HandlerAssets.

Section Handler.
  Context {W Frame Native C K : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_mapG Σ nat (handler_stack Id), !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Local Notation scope := (handler_stack Id).
  Local Notation result := (api_result Id Id).
  Variable p : scope -> procedures W Id Id Frame Native C K.
  Variable m : scope -> call_semantics W Id Id Frame Native.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable δ η : gname.
  Variable s : scope.
  Variable handle : Id.
  Local Notation inner := (scope_program p).
  Local Notation seq := (handler_sequence inner s (callback_start handle)).
  Local Notation wp := (sequential_wp seq δ).
  Local Notation active e := (push_frame (Some e) s).
  Local Notation run_handler e := (run_scope inner s (Some e) (callback_start handle e)).
  Local Notation enter f xs := (run_scope inner s None (Dispatching f xs [])).
  Local Notation core := (graph_runtime heap γ id extra).
  Local Notation shared := (physical δ core).
  Local Notation token := (machine_token (W:=W) (Id:=Id) δ).
  Local Notation hold := (root γ).
  Local Notation scopes := (scope_assets γ η).
  Local Notation linked t := (call_spec (m t) shared hold (stack_call (p t) δ)).
  Implicit Types (Φ : scope * result -> iProp Σ).

  Lemma wp_catch w e Φ :
    token (w,Some e) -∗ (token (w,None) ==∗ wp (run_handler e) Φ) -∗
    wp (CatchException e) Φ.
  Proof.
    iIntros "Ht H".
    iApply (sequential_lift seq δ _ (w,Some e) with "Ht").
    { do 2 eexists. apply CatchStep. }
    iIntros (q τ Hstep) "Ht".
    change (handler_advance inner s (callback_start handle) (CatchException e) (w,Some e) q τ) in Hstep.
    inversion Hstep; subst. by iApply "H".
  Qed.

  Lemma wp_leave w e r Φ :
    token (w,pending r) -∗ (token (w,pending r) ==∗ Φ (s,r)) -∗ wp (LeaveHandler e r) Φ.
  Proof.
    iIntros "Ht H". iApply (sequential_lift seq δ _ (w,pending r) with "Ht").
    { do 2 eexists. apply LeaveStep. }
    iIntros (q τ Hstep) "Ht".
    change (handler_advance inner s (callback_start handle) (LeaveHandler e r) (w,pending r) q τ) in Hstep.
    inversion Hstep; subst. iMod ("H" with "Ht") as "H". iModIntro.
    by iApply (sequential_done seq δ (s,r)).
  Qed.

  (* Enter the handler with a clear indicator and the caught identity
     borrowed as its argument. Its own result or exception escapes. *)
  Lemma wp_in_handler e w Φ :
    linked (active e) -∗ hold handle -∗ hold e -∗ shared w None -∗
    scopes (active e) -∗ frame_ticket η s -∗
    (∀ r t, ⌜call (m (active e)) handle [e] w r t⌝ -∗ hold handle -∗
      success_refs hold r -∗ scopes s -∗ shared t (pending r) -∗ Φ (s,r)) -∗
    wp (run_handler e) Φ.
  Proof.
    iIntros "#Hlink Hh He Hstate Hscope Hsaved Hpost".
    iPoseProof (dispatch_loan (p (active e)) (m (active e)) δ core hold
      with "Hlink") as "#Hcall".
    iApply (sequential_bind _ _ _ δ _ Φ (scope_context _ _ _ (Some e))).
    iApply (sequential_wand with "[Hh He Hstate]").
    - iApply ("Hcall" $! (handle,[e]) w with "[Hh He] Hstate").
      rewrite /dispatch_input /positional_refs big_sepL_singleton. by iFrame.
    - iIntros (r) "H". rewrite scope_end.
      iDestruct "H" as (t Hrun) "(((Hh & He) & Hr) & Ht & Hgraph & Hextra)".
      iEval (rewrite /positional_refs big_sepL_singleton) in "He".
      iApply (wp_leave t e r with "Ht"). iIntros "Ht".
      iMod (exit_scope γ η (heap t) s e (pending r) with "Hgraph Hscope Hsaved He")
        as "[Hgraph Hscope]".
      iModIntro. by iApply ("Hpost" with "[//] Hh Hr Hscope [$Ht $Hgraph $Hextra]").
  Qed.

  Theorem wp_handle_call f xs w Φ :
    (∀ mid e, extra mid (Some e) ==∗ extra mid None) ->
    (□ ∀ t, linked t) -∗ hold f -∗ positional_refs hold xs -∗ hold handle -∗
    scopes s -∗ shared w None -∗
    (∀ r t, ⌜handled_call m s f xs handle w r t⌝ -∗
      hold f -∗ positional_refs hold xs -∗ hold handle -∗ success_refs hold r -∗
      scopes s -∗ shared t (pending r) -∗ Φ (s,r)) -∗
    wp (enter f xs) Φ.
  Proof.
    iIntros (Hmove) "#Hlink Hf Hxs Hh Hscope Hstate Hpost".
    iPoseProof (dispatch_loan (p s) (m s) δ core hold with "Hlink") as "#Hcall".
    iApply (sequential_bind _ _ _ δ _ Φ (scope_context _ _ _ None)).
    iApply (sequential_wand with "[Hf Hxs Hstate]").
    - iApply ("Hcall" $! (f,xs) w with "[$Hf $Hxs] Hstate").
    - iIntros ([x|e]) "H"; rewrite scope_end;
        iDestruct "H" as (mid Hrun) "(((Hf & Hxs) & Hr) & Ht & Hgraph & Hextra)".
      + iApply (sequential_done seq δ (s,Returned x)).
        iApply ("Hpost" with "[] Hf Hxs Hh Hr Hscope [$Ht $Hgraph $Hextra]").
        iPureIntro. left. by exists x.
      + iApply (wp_catch mid e with "Ht"). iIntros "Ht".
        iMod (enter_scope γ η (heap mid) s e with "Hgraph Hscope")
          as "(Hgraph & Hscope & Hsaved & He)".
        iMod (Hmove with "Hextra") as "Hextra". iModIntro.
        iApply (wp_in_handler e mid with "Hlink Hh He [$Ht $Hgraph $Hextra] Hscope Hsaved").
        iIntros (r t Hhandler) "Hh Hr' Hscope Hstate".
        iApply ("Hpost" with "[] Hf Hxs Hh Hr' Hscope Hstate").
        iPureIntro. right. by exists e,mid.
  Qed.
End Handler.
