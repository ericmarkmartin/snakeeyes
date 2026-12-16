From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Interop.
From SnakeEyes.Iris Require Import Contract Effects Methods Argument ItemCalls.

Definition positional_refs {Σ : gFunctors} {Id} (hold : Id -> iProp Σ) (xs : list Id) :=
  ([∗ list] x ∈ xs, hold x)%I.

Section Boundary.
  Context {Σ : gFunctors} {W Id E Frame Native : Type}.
  Variable m : call_semantics W Id E Frame Native.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation args := (Id * list Id)%type.
  Local Notation result := (api_result Id E).
  Local Notation entry := (binding Σ args result).
  Local Notation kind := (destination Frame Native).
  Local Notation refs := (positional_refs hold).
  Implicit Types (k : kind) (b : entry).

  (* All languages borrow the evaluated callable and positional
     arguments. The returned reference is separate from those loans. *)
  Definition call_spec b := item_call_spec runtime hold refs hold (call m) b.
  Definition body_spec k b :=
    selected_item_spec runtime hold refs hold (resolve m) (enter m k) k b.
  Definition resolution (read : binding Σ args kind) :=
    item_choice_spec runtime hold refs (resolve m) read.

  Theorem link read (bodies : kind -> entry) :
    resolution read -∗
    (□ ∀ k, body_spec k (bodies k)) -∗
    call_spec (item_selection read bodies).
  Proof. exact (implement_selection runtime hold refs hold (resolve m) (enter m) read bodies). Qed.

  (* An open proof of a frame or a native entry can itself use the
     linked calling convention after taking a guarded step. This leaves
     no unguarded assumption that the same call is already correct. *)
  Theorem link_recursive read (bodies : kind -> entry) :
    resolution read -∗
    (□ ∀ k, ▷ call_spec (item_selection read bodies) -∗ body_spec k (bodies k)) -∗
    call_spec (item_selection read bodies).
  Proof.
    iIntros "#Hread #Hbodies". iLöb as "IH".
    iApply (link with "Hread"). iIntros "!>" (k). by iApply "Hbodies".
  Qed.

  Lemma run_known b k f xs w :
    resolve m f xs w = k ->
    call_spec b -∗ hold f -∗ refs xs -∗ runtime w None -∗
    run_effect runtime b (f,xs) (enter m k f xs) w
      (λ out _, hold f ∗ refs xs ∗ success_refs hold out).
  Proof.
    iIntros (Hk) "#H Hf Hxs Hw". rewrite /run_effect -(call_selected _ _ _ _ _ Hk).
    by iApply ("H" with "Hf Hxs Hw").
  Qed.

  Lemma run_unary_entry b k action f x w :
    unary_entry m k action -> resolve m f [x] w = k ->
    call_spec b -∗ hold f -∗ hold x -∗ runtime w None -∗
    run_effect runtime b (f,[x]) (action x) w
      (λ out _, hold f ∗ hold x ∗ success_refs hold out).
  Proof.
    iIntros (Hentry Hk) "#H Hf Hx Hw".
    iPoseProof ("H" $! f [x] w with "Hf [Hx] Hw") as "Hcall".
    { rewrite /positional_refs big_sepL_singleton. done. }
    iApply (run_wand with "Hcall"). iIntros (out) "Hr".
    iDestruct "Hr" as (after Hrun) "[Hrefs Hw]".
    rewrite /positional_refs big_sepL_singleton. iExists after. iFrame.
    iPureIntro. by apply (call_unary _ _ _ _ _ _ _ _ Hentry Hk).
  Qed.

  Corollary run_echo b k f x w :
    unary_entry m k succeed -> resolve m f [x] w = k ->
    call_spec b -∗ hold f -∗ hold x -∗ runtime w None -∗
    run b (f,[x]) (λ out, ⌜out = Returned x⌝ ∗ hold f ∗ hold x ∗ hold x ∗ runtime w None)%I.
  Proof.
    iIntros (Hentry Hk) "H Hf Hx Hw".
    iPoseProof (run_unary_entry _ _ _ _ _ _ Hentry Hk with "H Hf Hx Hw") as "Hecho".
    iApply (run_wand with "Hecho").
    iIntros (out) "Hr". iDestruct "Hr" as (after Hrun) "[Hrefs Hw]".
    destruct Hrun as [-> ->]. iDestruct "Hrefs" as "($ & $ & $)". by iFrame.
  Qed.

  Theorem run_nested_frame b native f callback w body :
    unary_entry m (NativeEntry native) (relay m) ->
    resolve m f [callback] w = NativeEntry native ->
    resolve m callback [] w = PythonFrame body ->
    call_spec b -∗ hold f -∗ hold callback -∗ runtime w None -∗
    run_effect runtime b (f,[callback]) (enter m (PythonFrame body) callback []) w
      (λ out _, hold f ∗ hold callback ∗ success_refs hold out).
  Proof.
    iIntros (Hentry Hk Hframe) "H Hf Hx Hw".
    rewrite /run_effect -(call_selected _ _ _ _ _ Hframe).
    by iApply (run_unary_entry _ _ _ _ _ _ Hentry Hk with "H Hf Hx Hw").
  Qed.
End Boundary.
