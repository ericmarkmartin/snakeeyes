From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Methods Effects Result VectorArguments.
From SnakeEyes.Iris Require Import Ownership Contract Effects Methods VectorArguments.

(* The prefix can hold any saved representation. Exchanging it says
   nothing about the liveness of the object denoted by the old bits. *)
Section Prefix.
  Context {Σ : gFunctors} {Cell Arg Result : Type}.
  Variable slot : Cell -> iProp Σ.
  Variable exchange : binding Σ Cell Cell.

  Definition exchange_spec : iProp Σ :=
    (□ ∀ old next, slot old -∗
       run exchange next (λ saved, ⌜saved = old⌝ ∗ slot next))%I.

  Variable call : binding Σ Arg Result.

  Definition using_prefix : binding Σ (Cell * Arg) Result.
  Proof.
    refine {| run := λ p Φ, run exchange p.1 (λ saved,
      run call p.2 (λ out, run exchange saved (λ _, Φ out))) |}.
    iIntros (p Φ Ψ) "H Hk". iApply (run_wand exchange with "H").
    iIntros (saved) "H". iApply (run_wand call with "H").
    iIntros (out) "H". iApply (run_wand exchange with "H").
    iIntros (ignored) "H". by iApply "Hk".
  Defined.

  (* The continuation is applied after restoration, including the case
     in which the nested call signals an exception. *)
  Lemma run_using_prefix old next arg (Φ : Result -> iProp Σ) :
    exchange_spec -∗ slot old -∗
    (slot next -∗ run call arg (λ out, slot next ∗ (slot old -∗ Φ out))) -∗
    run using_prefix (next,arg) Φ.
  Proof.
    iIntros "#Hexchange Hold Hcall".
    iApply (run_wand exchange with "(Hexchange Hold)").
    iIntros (saved) "[-> Hnext]".
    iApply (run_wand call with "(Hcall Hnext)").
    iIntros (out) "[Hnext Hk]". iApply (run_wand exchange with "(Hexchange Hnext)").
    iIntros (ignored) "[_ Hold]". by iApply "Hk".
  Qed.
End Prefix.

(* A logical realization. The state and the client each own one half
   of the current contents, so the returned value is the old value and
   a competing full exchange cannot be framed across the operation. *)
Section Logical.
  Context {Cell : Type} `{!ghost_varG Σ Cell}.
  Variable κ : gname.

  Definition prefix_cell (old : Cell) : iProp Σ := ghost_var κ (1/2) old.

  Definition logical_exchange : binding Σ Cell Cell.
  Proof.
    refine {| run := λ next Φ, (∀ old, prefix_cell old ==∗ prefix_cell next ∗ Φ old)%I |}.
    iIntros (next Φ Ψ) "H Hk". iIntros (old) "Hs".
    iMod ("H" with "Hs") as "[$ H]". iModIntro. by iApply "Hk".
  Defined.

  Lemma logical_exchange_spec : ⊢ exchange_spec prefix_cell logical_exchange.
  Proof.
    iIntros "!>" (old next) "Hclient". iIntros (saved) "Hs".
    iDestruct (ghost_var_agree with "Hs Hclient") as %Heq.
    iMod (ghost_var_update_halves next with "Hs Hclient") as "[$ $]". done.
  Qed.
End Logical.

Section Method.
  Context {Cell W E Key : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable rest : W -> option E -> iProp Σ.
  Variable key_of : W -> Id -> option Key.
  Variable invoke : Id -> vector_args Id -> effect W Id E.
  Variable encode : Id -> Cell.
  Variable slot : Cell -> iProp Σ.
  Variable tail : list Id -> iProp Σ.
  Local Notation runtime := (vector_runtime γ heap rest).

  Definition headed_array (values : list Id) : iProp Σ :=
    match values with
    | [] => False%I
    | x :: xs => (slot (encode x) ∗ tail xs)%I
    end.

  Definition prefix_access (permission : option Id) : iProp Σ :=
    match permission with None => emp%I | Some x => slot (encode x) end.

  (* With an explicit receiver the permission never extends to the
     cell before the original array. Skipping the receiver exposes its
     cell as a prefix only if the caller allowed it. *)
  Lemma receiver_as_argument offset f x a :
    slot (encode x) ∗ tail (vector_values a) ⊣⊢
    prefix_access (forwarded_prefix offset x (Target f (Some x))) ∗
      headed_array (vector_values (method_vector (Target f (Some x)) a)).
  Proof. by rewrite /prefix_access /= left_id. Qed.

  Lemma receiver_as_prefix (offset : bool) f x a :
    slot (encode x) ∗ tail (vector_values a) ⊣⊢
    (if offset then emp else slot (encode x)) ∗
    prefix_access (forwarded_prefix offset x (Target f None)) ∗
      tail (vector_values (method_vector (Target f None) a)).
  Proof. by destruct offset; rewrite /prefix_access /= ?left_id. Qed.

  (* A bound method can borrow the prefix to prepend its receiver.
     Give the entire array to the nested call, recover it and restore
     the original cell. The result and pending exception pass through. *)
  Lemma run_bound_prefix exchange entry f x names a w old :
    let t := Target f (Some x) in
    let actual := method_vector t a in
    valid_vector (key_of w) (heap w) names a ->
    exchange_spec slot exchange -∗
    vector_call_spec γ heap rest key_of invoke headed_array entry -∗
    slot old -∗ tail (vector_values a) -∗ target_refs γ t -∗ argument_roots γ names a -∗
    runtime w None -∗
    run_effect runtime (using_prefix exchange entry) (encode x,(f,names,actual))
      (invoke f actual) w
      (λ out _, slot old ∗ tail (vector_values a) ∗ target_refs γ t ∗
         argument_roots γ names a ∗ success_refs (root γ) out)%I.
  Proof.
    iIntros (t actual Hv) "#Hexchange #Hcall Hold Htail Htarget Hargs Hw".
    iAssert ⌜live (heap w) x⌝%I as %Hx.
    { iDestruct "Hw" as (roots) "[Hs _]". iDestruct "Htarget" as "[_ Hx]".
      iApply (root_live with "Hs Hx"). }
    iCombine "Htarget Hargs" as "Hinput". rewrite forward_argument_roots.
    iDestruct "Hinput" as "[Hf Hargs]".
    iApply (run_using_prefix slot with "Hexchange Hold").
    iIntros "Hcell".
    iPoseProof ("Hcall" $! f names actual w with "[] Hf Hargs [Hcell Htail] Hw") as "H".
    { iPureIntro. by apply valid_prepend. }
    { by iFrame. }
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[(Hf & Hargs & [Hcell Htail] & Hout) Hw]".
    iFrame "Hcell". iIntros "Hold".
    iAssert (target_refs γ t ∗ argument_roots γ names a)%I with "[Hf Hargs]"
      as "[Htarget Hargs]".
    { rewrite forward_argument_roots. by iFrame. }
    iExists after. by iFrame.
  Qed.
End Method.

Section Example.
  Context {E Cell : Type} `{!ghost_varG Σ Cell}.

  Definition failing_call (e : E) : binding Σ unit (api_result unit E).
  Proof.
    refine {| run := λ _ Φ, Φ (Raised e) |}.
    iIntros (u Φ Ψ) "H Hk". by iApply "Hk".
  Defined.

  (* Both invocations use the same scratch cell. The second call
     temporarily overwrites the receiver installed by the first. *)
  Example nested_prefix_error (saved first second : Cell) (e : E) :
    ⊢ |==> ∃ κ, prefix_cell κ saved ∗
      run (using_prefix (logical_exchange κ)
             (using_prefix (logical_exchange κ) (failing_call e))) (first, (second, tt))
        (λ out, prefix_cell κ saved ∗ ⌜out = Raised e⌝)%I.
  Proof.
    iMod (ghost_var_alloc saved) as (κ) "[Hstate Hcaller]".
    iModIntro. iExists κ. iFrame "Hstate". iPoseProof (logical_exchange_spec (Cell:=Cell) κ) as "#Hex".
    iApply (run_using_prefix (prefix_cell κ) with "Hex Hcaller"). iIntros "Hfirst".
    iApply (run_using_prefix (prefix_cell κ) with "Hex Hfirst"). iIntros "Hsecond".
    iFrame "Hsecond". iIntros "$ $". done.
  Qed.
End Example.
