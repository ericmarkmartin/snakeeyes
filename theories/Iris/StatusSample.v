From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Tracing Lookup ParseArgs ArgumentSlots
  GraphArguments ArgumentExample RequiredObject RequiredSample FirstSlot NullOutput.
From SnakeEyes.Iris Require Import Contract Loan Realization Ownership Collection CountedGraph CountedSweep
  CursorState ArgumentSlots GraphArguments RequiredHandle RequiredSample NullOutput NullSample
  GraphStatus.

Section Handle.
  Context `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (option Id),
    !ghost_varG Σ (cursor_cell Id)}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable system typ : Id.
  Local Notation state := (counted γ ρ system typ).
  Local Notation words := (cells (handle (O:=Id))).

  Definition first_status :=
    loan_binding (keep_first γ ρ system typ) (graph_status γ ρ).

  Theorem realize_first_status : realizable first_status.
  Proof. apply realize_loan; [apply realize_first|apply realize_status]. Qed.

  Theorem run_first_status p h rs t bytes d ps old tail :
    valid TupleInput p bytes (Some t) -> length (d :: ps) = arity p ->
    (omitted p h t -> old = None) ->
    let r := receipt system typ p h t in
    let out := null_result system typ p h t in
    root γ t -∗ words (d :: ps) (old :: tail) -∗ state h (rs ⊎ {[+ t +]}) None -∗
    run first_status (t,bytes,d,ps) (λ z,
      ⌜z = optional_status out⌝ ∗ words (d :: ps) (patch Some (old :: tail) (writes r)) ∗
      state h rs (pending out))%I.
  Proof.
    iIntros (Hp Hlen Hready r out) "Ht Hd Hw".
    iPoseProof (run_nullable γ ρ system typ p h rs t bytes d ps old tail Hp Hlen Hready
      with "Ht Hd Hw") as "H".
    iApply (run_wand with "H"). iIntros (v) "(Hv & Hd & Hw)".
    iPoseProof (run_status γ ρ id (reserve γ system typ) h rs out v with "Hv Hw") as "H".
    iApply (run_wand with "H"). by iIntros (z) "[$ $]".
  Qed.
End Handle.

(* The two formats are |OO and O|O. Tracked ownership after
   classification includes no result root, even when the two
   supplied items are identical or one points to the other. *)
Definition selected (k : fixture) (allow : bool) : api_result (option nat) nat :=
  match k with
  | Original ArgumentExample.Empty => if allow then Returned None else Raised typ
  | Original Other => Raised system
  | _ => Returned (Some value)
  end.
Definition edited (k : fixture) :=
  match k with
  | Original ArgumentExample.Empty | Original Other => []
  | Original Single => [Some value]
  | Original Repeated => [Some value;Some value]
  | Distinct _ => [Some value;Some second]
  end.
Definition remaining k allow := with_indicator reserved (pending (selected k allow)).
Definition final_heap k allow := sweep (input k) (remaining k allow).
Definition collectable k allow := candidates (input k) (remaining k allow).

Lemma result_exact k allow :
  null_result system typ (empty_pattern allow) (input k) target = selected k allow.
Proof. by destruct k as [[| | |]|[|]],allow; vm_compute. Qed.
Lemma edits_exact k allow :
  writes (receipt system typ (empty_pattern allow) (input k) target) = edited k.
Proof. by destruct k as [[| | |]|[|]],allow; vm_compute. Qed.
Lemma retired_input k allow : ∃ d, collectable k allow !! target = Some d.
Proof.
  destruct k as [[| | |]|[|]],allow; vm_compute; by eexists.
Qed.
Lemma retired_result k allow : ∃ d, collectable k allow !! value = Some d.
Proof.
  destruct k as [[| | |]|[|]],allow; vm_compute; by eexists.
Qed.
Lemma retired_second linked allow :
  collectable (Distinct linked) allow !! second = Some (record 0 Ordinary).
Proof. by destruct linked,allow; vm_compute. Qed.


Section Accounting.
  Context `{!objectsG Σ nat, !ghost_varG Σ (option nat)}.
  Local Notation state := (λ γ ρ, counted γ ρ system typ).

  Definition finished γ ρ k allow :=
    (state γ ρ (final_heap k allow) reserved (pending (selected k allow)) ∗
     group_facts γ (records (final_heap k allow)) ∗ retired γ target ∗ retired γ value ∗
     match k with Distinct _ => retired γ second | Original _ => emp end)%I.

  Theorem finish γ ρ k allow :
    state γ ρ (input k) reserved (pending (selected k allow)) -∗
    group_facts γ (records (input k)) ==∗ finished γ ρ k allow.
  Proof.
    iIntros "Hw Hfacts".
    iMod (counted_sweep γ ρ (reserve γ system typ (input k)) (input k) reserved
      (pending (selected k allow)) with "[$Hw $Hfacts]") as "([Hw Hfacts] & #Hdead)".
    destruct (retired_input k allow) as [a Ha]. destruct (retired_result k allow) as [b Hb].
    iModIntro. iFrame "Hw Hfacts". iSplit.
    - by iApply (retired_member _ _ _ _ Ha with "Hdead").
    - iSplit; first by iApply (retired_member _ _ _ _ Hb with "Hdead").
      destruct k as [s|linked]; first done.
      by iApply (retired_member _ _ _ _ (retired_second linked allow) with "Hdead").
  Qed.

  Context `{!ghost_varG Σ (cursor_cell nat)}.

  (* Execute the parser, slot load, nullable promotion, argument
     release and classifier before collecting. *)
  Theorem execute_status k allow :
    ⊢ |==> ∃ γ ρ d e,
      finished γ ρ k allow ∗
      cells handle [d;e] (patch Some [None;Some value] (edited k)).
  Proof.
    iMod (start_fixture k) as (γ ρ) "(Hw & Ht & Hfacts)".
    iMod (new_cell (inr (None : option nat))) as (d) "Hd".
    iMod (new_cell (inr (Some value))) as (e) "He".
    set p := empty_pattern allow.
    iPoseProof (run_first_status γ ρ system typ p (input k) reserved target (format p) d [e] None
      [Some value] (empty_valid _ _ (or_introl eq_refl)) (eq_sym (empty_arity allow))
      (λ _, eq_refl) with "Ht [Hd He] Hw") as "H"; first by iFrame.
    iMod (realize_first_status γ ρ system typ (target,format p,d,[e]) _ with "H") as (z) "H".
    iEval (unfold p; rewrite result_exact edits_exact) in "H".
    iDestruct "H" as "(%Hz & Hd & Hw)".
    iMod (finish γ ρ k allow with "Hw Hfacts") as "Hfinished".
    iModIntro. iExists γ,ρ,d,e. by iFrame.
  Qed.
End Accounting.
