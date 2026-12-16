From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants.
From SnakeEyes.Palladium Require Import Language Execution StackWP.
From SnakeEyes.CAPI Require Import NativeMachine NativeFocus NativeRuns NativeStart NativeReturn
  NativePair NativeCells NativeRead NativeWP.

Section Pair.
  Context {W Id Frame Native A B : Type}.
  Variable choose : Id -> list Id -> W * state -> destination Frame Native.
  Variable python : participant (W * state) Id Id Frame A B.
  Variable ptr : pointers Id.
  Variable launch : Native -> Id -> list Id -> option runtime_expr.
  Variable imports : addr -> list val -> W -> option Id -> service Id -> W -> Prop.
  Variable fallback : positional W Id Id.
  Local Notation native := (caesium_participant ptr launch imports fallback).
  Local Notation p := (mixed choose python native).
  Context `{!invGS Σ, !ghost_varG Σ (machine_state (W*state) Id)}.
  Variable δ : gname.
  Local Notation wp := (stack_wp p δ).
  Local Notation run e ks := (wp (Executing (inr (Running e)) ks)).
  Local Notation token := (machine_token (W:=W*state) (Id:=Id) δ).
  Local Notation reduce := (wp_reduction choose python ptr launch imports fallback δ).
  Implicit Types (Φ : api_result Id Id -> iProp Σ).

  Lemma wp_enter_pair f fn self obj σ w ks Φ :
    σ.(st_fntbl) !! f = Some fn -> fn.(f_local_vars) = [] -> pair_layout fn ->
    token ((w,σ),None) -∗
    (∀ a b hs, ⌜pair_storage fn self obj σ a b hs⌝ -∗
      token ((w,entry_state σ hs),None) -∗ run (entry_code fn [a;b]) ks Φ) -∗
    run (invoke_c f (pair_values self obj)) ks Φ.
  Proof.
    iIntros (Hfn Hlocal Hlayout) "Ht H".
    have Hvs : Forall2 has_layout_val (pair_values self obj) fn.(f_args).*2.
    { unfold pair_layout in Hlayout. rewrite Hlayout. repeat constructor. }
    iApply (wp_instruction_later choose python ptr launch imports fallback δ []
      _ _ _ _ _ _ _ _ (failure_step _ _ _ _ Hfn Hvs) with "Ht").
    iNext. iIntros (q τ Hstep) "Ht".
    destruct (enter_inv _ _ _ _ _ _ Hfn Hlocal Hstep) as [[-> ->]|(ls & hs & Ha & -> & ->)].
    - iModIntro. by iApply (wp_failed with "Ht").
    - have Heq := Forall2_length _ _ _ (proj1 Ha). unfold pair_layout in Hlayout.
      rewrite Hlayout in Heq. destruct ls as [|a [|b [|c ls]]]; try discriminate.
      iModIntro. by iApply ("H" $! a b hs with "[//] Ht").
  Qed.

  Lemma wp_pointer_load K l obj n σ w err ks Φ :
    has_layout_loc l (ot_layout PtrOp) ->
    stack_bytes l (val_of_loc obj) n σ.(st_heap).(hs_heap) ->
    token ((w,σ),err) -∗
    (token ((w,σ),err) -∗ run (plug K (of_val (val_of_loc obj))) ks Φ) -∗
    run (plug K (read_pointer Na1Ord l)) ks Φ.
  Proof.
    iIntros (Hl Hb) "Ht H".
    iApply (reduce K _ _ _ _ _ _ _ _ (read_pointer_first _ _ _ _ Hl Hb) with "Ht").
    iIntros "Ht".
    iApply (reduce K _ _ _ _ _ _ _ _ (read_pointer_second l obj n
      (heap_fmap (heap_upd l (val_of_loc obj) take_read) σ) Hl
      (bytes_read _ _ _ _ Hb)) with "Ht").
    destruct σ as [[h m] ft]. unfold heap_fmap. cbn [st_heap hs_heap hs_allocs st_fntbl].
    rewrite (bytes_restore _ _ _ _ Hb). done.
  Qed.

  Lemma wp_free_frame rf r σ τ w ks Φ :
    released rf σ τ ->
    token ((w,σ),pending r) -∗
    (token ((w,τ),pending r) -∗ wp (Returning r ks) Φ) -∗
    run (closing rf (exit_value ptr r)) ks Φ.
  Proof.
    iIntros (Hfree) "Ht H".
    have Hred : reduces (closing rf (exit_value ptr r)) σ (of_val (exit_value ptr r)) τ.
    { intros u t. split.
      - intros H. have Hprim := under_context [] _ _ _ _ H.
        apply closing_instruction in Hprim as [Hu [Hf Hft]].
        split; first done. destruct Hfree as [Hfree Hτ].
        have Heq := free_blocks_inj _ _ _ _ _ Hf Hfree.
        destruct τ,t. cbn in Heq,Hft,Hτ. by f_equal; congruence.
      - intros [-> ->]. destruct τ. destruct Hfree as [Hf Hft]. cbn in Hft. subst.
        apply (StmtStep (Return (Val (exit_value ptr r))) rf). by apply ReturnS. }
    iApply (reduce [] _ _ _ _ _ _ _ _ Hred with "Ht"). iIntros "Ht".
    by iApply (wp_exit choose python ptr launch imports fallback δ with "Ht H").
  Qed.
End Pair.
