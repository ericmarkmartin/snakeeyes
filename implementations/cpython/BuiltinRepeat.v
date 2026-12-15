From iris.base_logic.lib Require Import ghost_map invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects ObjectTable MethodDef CFunctions FunctionStorage.
From SnakeEyes.Iris Require Import Ownership CFunctions.
From SnakeEyes.CAPI Require Import Binary Reference MethodDef CFunctions.
From SnakeEyes.CPython Require Import ReferenceCounts CFunctionFrame CFunctionCheck
  CFunctionClients CFunctionHeap CFunctionInstall CFunctionOpen VectorFields VectorBuiltin
  CheckCallFrame BuiltinVectorFrame BuiltinEcho RecursionOverflow BuiltinBudget.

Local Open Scope Z_scope.

Section Repeat.
  Context {Fn E : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_mapG Σ Id (builtin Id Fn)}.
  Local Notation W := (function_world Id Fn).
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable ordinary method : Id.
  Variable header : loc -> iProp Σ.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable retain : loc.
  Variable class : E -> loc.
  Variable tls t : loc.
  Variable extra : option E -> iProp Σ.
  Variable env : builtin_vector_symbols.
  Variable q : Qp.
  Variable n : Z.
  Variable rec : recursion_symbols.
  Variable vector : vector_symbols.
  Variable checker : check_symbols.

  Local Notation class_of := (@builtin_class Id Fn ordinary method).
  Local Notation rest := (echo_outer class tls t extra env q n).
  Local Notation inner := (echo_inner class tls t extra n).
  Local Notation runtime := (function_runtime γ η ptr outside rest class_of).
  Local Notation receiver := (counted_receiver γ ptr).
  Local Notation ref := (reference receiver).
  Local Notation registered := (echo_code address retain).
  Local Notation ready := (callable_function γ η ptr class_of header N address registered).
  Local Notation code := (echo_caller_code tls env retain vector checker).

  Definition echo_ready e bits h x b w :=
    (builtin_vector_class e OneArg bits ∗ ready e OneArg h x b w)%I.

  (* A known C echo with an available budget cannot fail. It returns
     another root and the complete capability for a further call. *)
  Theorem wp_budget_echo vector_api call e slot fn bits h x b p y w :
    echo_symbols_agree env rec vector -> 0 <= n <= max_int i32 ->
    one_argument e = fn_loc slot -> address (callback_code b) = fn_loc fn ->
    code vector_api call slot -∗ echo_recursion_code rec -∗
    echo_ready e bits h x b w -∗ ref p y -∗ runtime w None -∗
    WP call_pair call h p {{ v, ⌜v = val_of_loc (ptr y)⌝ ∗ root γ y ∗
       echo_ready e bits h x b w ∗ ref p y ∗ runtime w None }}.
  Proof.
    iIntros (Hnames Hn Hslot Hfn) "Hcode Hrec [Hclass Hready] Hy Hw".
    iPoseProof (link_budget_echo γ η ptr outside ordinary method class tls t extra env q n
      rec retain vector checker vector_api call slot Hnames Hn with "Hcode Hrec") as "Hsource".
    iPoseProof (wp_callable_echo γ η ptr outside rest inner ordinary method header N address
      retain (succeed tt) (echo_token env q) vector env t _ e call slot fn bits h x b p y w
      Hslot Hfn ltac:(by intros mid [_ ->]) with "Hsource Hclass Hready Hy Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(Hclass & Hready & Hy & Hout)".
    iDestruct "Hout" as "[(%Hv & Hroot & Hw)|[_ Hfail]]".
    - iFrame. iPureIntro. exact (proj1 Hv).
    - iDestruct "Hfail" as (err after [Hbad _]) "_". discriminate.
  Qed.

  Fixpoint echo_calls (count : nat) call h p y (Q : iProp Σ) : iProp Σ :=
    match count with
    | O => Q
    | S k => (WP call_pair call h p {{ v,
        ⌜v = val_of_loc (ptr y)⌝ ∗ echo_calls k call h p y Q }})%I
    end.

  Lemma echo_calls_wand count call h p y (P Q : iProp Σ) :
    echo_calls count call h p y P -∗ (P -∗ Q) -∗ echo_calls count call h p y Q.
  Proof.
    induction count as [|k IH]; simpl; iIntros "Hcalls Hpost"; first by iApply "Hpost".
    iApply (wp_wand with "Hcalls"). iIntros (v) "[$ Hcalls]".
    by iApply (IH with "Hcalls Hpost").
  Qed.

  (* A finite sequence of calls, with no intervening releases. Each
     call returns the same pointer. The roots accumulate while the
     entry budget and thread's exception state are restored each time. *)
  Theorem wp_repeat_echo count vector_api call e slot fn bits h x b p y w :
    echo_symbols_agree env rec vector -> 0 <= n <= max_int i32 ->
    one_argument e = fn_loc slot -> address (callback_code b) = fn_loc fn ->
    code vector_api call slot -∗ echo_recursion_code rec -∗
    echo_ready e bits h x b w -∗ ref p y -∗ runtime w None -∗
    echo_calls count call h p y
      (([∗ list] item ∈ replicate count y, root γ item) ∗
       echo_ready e bits h x b w ∗ ref p y ∗ runtime w None).
  Proof.
    have Hp : Persistent (code vector_api call slot) by destruct vector_api; apply _.
    iIntros (Hnames Hn Hslot Hfn) "#Hcode #Hrec Hready Hy Hw".
    iInduction count as [|k] "IH".
    - simpl. by iFrame.
    - simpl. iPoseProof (wp_budget_echo _ _ _ _ _ _ _ _ _ _ _ _ Hnames Hn Hslot Hfn
        with "Hcode Hrec Hready Hy Hw") as "H".
      iApply (wp_wand with "H"). iIntros (v) "($ & Hroot & Hready & Hy & Hw)".
      iApply (echo_calls_wand with "(IH Hready Hy Hw)"). iIntros "H". by iFrame.
  Qed.
End Repeat.
