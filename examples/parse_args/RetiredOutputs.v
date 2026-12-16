From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing ParseArgs
  ArgumentSlots GraphArguments ArgumentExample.
From SnakeEyes.Iris Require Import Contract Ownership Collection Tracing GraphBootstrap CountedGraph
  CountedSweep GraphArguments.
From SnakeEyes.CAPI Require Import Unary Binding CString AsciiConversion ParseArgs
  ArgumentSlots HandleTable HandleDrop PositionLink PositionReport TemporaryInt.
Require SnakeEyes.Runtime.RequiredSample SnakeEyes.Iris.RequiredSample.
From SnakeEyes.Examples.ParseArgs Require Import Code ReadAndDrop.

(* Use the same tuple subclass and reserved exceptions as the Iris
   parser examples. The two formats have identical calling conventions. *)
Definition pattern_for := Runtime.RequiredSample.pattern_for.
Definition expected := Runtime.RequiredSample.expected.

Definition remaining k both := with_indicator reserved (pending (status (expected k both))).
Definition collected k both := sweep (snapshot k) (remaining k both).
Definition doomed k both := candidates (snapshot k) (remaining k both).

Lemma decision_is k both :
  parsed_pair system typ (pattern_for both) (snapshot k) target = expected k both.
Proof. exact (Runtime.RequiredSample.report_exact (Runtime.RequiredSample.Original k) both). Qed.

Lemma drops_owner k both : doomed k both !! target = Some (receiver k).
Proof. by destruct k,both; vm_compute. Qed.

Lemma drops_child k both : doomed k both !! value = Some (record 0 Ordinary).
Proof. by destruct k,both; vm_compute. Qed.

(* This function is pure. Its first argument is the representation
   while the object was live. No post-call expression loads it. *)
Definition representations (image : val) (k : sample) (both : bool) a b :=
  match k with
  | ArgumentExample.Single => if both then [a;b] else [image;b]
  | ArgumentExample.Repeated => [image;image]
  | _ => [a;b]
  end.

Lemma records_words k both a b (tab : table nat) :
  patch (ArgumentSlots.encode (address tab)) [a;b] (writes (expected k both)) =
    representations (val_of_loc (address tab value)) k both a b.
Proof. by destruct k,both. Qed.

Section Client.
  Context `{!objectsG Σ nat, !ghost_varG Σ (option nat)}.
  Local Notation state := (λ γ ρ, counted γ ρ system typ).

  (* Only the argument tuple and the two exception reserves are
     rooted at entry. The output cells cannot keep a child alive. *)
  Lemma starting_state k :
    ⊢ |==> ∃ γ ρ, state γ ρ (snapshot k) initial_roots None ∗
      root γ target ∗ group_facts γ (records (snapshot k)).
  Proof. exact (Iris.RequiredSample.start_fixture (Runtime.RequiredSample.Original k)). Qed.

  Context `{!refinedcG Σ}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable tab : table nat.
  Local Notation ptr := (address tab).
  Local Notation reader := (formats γ ρ system typ tab supplied direct TupleInput 2%nat).

  Theorem wp_retired_outputs k both client pair api release f bytes d e a b :
    matches (pattern_for both) bytes ->
    let image := val_of_loc (ptr value) in
    let code := encode_result (λ _, 1%Z) 0%Z (status (expected k both)) in
    let after := collected k both in
    fntbl_entry client (impl_client_read_and_drop release pair) -∗
    fntbl_entry pair (impl_client_pair api) -∗ reader api -∗ drops γ tab release -∗
    name f bytes -∗ cells [d;e] [a;b] -∗ state γ ρ (snapshot k) initial_roots None -∗
    root γ target -∗ group_facts γ (records (snapshot k)) -∗
    WP Call (Val client) [Val (ptr target); Val f.1; Val d; Val e] {{ v,
      ⌜val_to_Z v i32 = Some code.1⌝ ∗ name f bytes ∗
      cells [d;e] (representations image k both a b) ∗
      state γ ρ after reserved code.2 ∗ group_facts γ (records after) ∗
      retired γ target ∗ retired γ value ∗ ⌜¬ live after value⌝ }}.
  Proof.
    iIntros (Hm image code after) "Hfn Hpair Hapi Hdrop Hf Hd Hw Ht Hfacts".
    have Hp := Runtime.RequiredSample.pattern_valid target both bytes Hm.
    have Hn := Runtime.RequiredSample.pattern_size both.
    iPoseProof (wp_swept_pair γ ρ system typ tab client pair api release (pattern_for both)
      f bytes target (snapshot k) reserved d e a b Hp Hn
      with "Hfn Hpair Hapi Hdrop Ht Hf Hd Hw Hfacts") as "H".
    iEval (rewrite decision_is) in "H".
    iApply (wp_wand with "H").
    iIntros (v) "(Hf & (%Hv & Hd & [Hs Hr]) & Hfacts & #Hdead)".
    iEval (rewrite records_words) in "Hd".
    iDestruct (retired_member _ _ _ _ (drops_owner k both) with "Hdead") as "#Ht".
    iDestruct (retired_member _ _ _ _ (drops_child k both) with "Hdead") as "#Hx".
    iDestruct (retired_absent with "Hs Hx") as %[_ Hgone].
    have Hcode : code.2 = pending (status (expected k both))
      by unfold code; destruct (status (expected k both)).
    rewrite Hcode. by iFrame "∗ #".
  Qed.
End Client.
