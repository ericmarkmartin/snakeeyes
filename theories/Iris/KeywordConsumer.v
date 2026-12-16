From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text ParseArgs ParseKeywords ParseUnits KeywordEvaluate
  KeywordFinalizer KeywordFrames KeywordConsumer.
From SnakeEyes.Iris Require Import Contract Realization Ownership StateStep ParseUnits
  KeywordReader KeywordFrames KeywordFinalizer KeywordParticipant.

(* A general client pattern. The snapshot is a separate value. All
   permissions for the original cell are available to the callback. *)
Section Use.
  Context {Σ : gFunctors} {A D X Y E : Type}.
  Variable parser : binding Σ A (answer Y E).
  Variable load : binding Σ D X.
  Variable drop : binding Σ (D * D) unit.

  Definition consume (p r : D) : binding Σ A (api_result X E).
  Proof.
    refine {| run := λ a Φ, run parser a (λ result,
      match outcome result with
      | Raised e => Φ (Raised e)
      | Returned _ => run load r (λ saved, run drop (p,r) (λ _, Φ (Returned saved)))
      end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (result) "H". destruct (outcome result) as [_|e]; last by iApply "Hk".
    iApply (run_wand with "H"). iIntros (old) "H".
    iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Lemma realize_consume p r :
    realizable parser -> realizable load -> realizable drop -> realizable (consume p r).
  Proof.
    iIntros (Hparse Hload Hdrop a Φ) "H".
    iMod (Hparse a _ with "H") as (result) "H".
    destruct (outcome result) as [_|e]; last by iExists (Raised e).
    iMod (Hload r _ with "H") as (old) "H".
    iMod (Hdrop (p,r) _ with "H") as (_) "H". by iExists (Returned old).
  Qed.
End Use.

Section Consume.
  Context `{!objectsG Σ nat, !ghost_varG Σ (world * option nat * option nat),
    !ghost_varG Σ (field * cell_state value)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable changed : Z.

  Local Notation live := (runtime γ η).

  Definition word r n := slot γ Test r (Stored (Scalar n)).
  Definition read_word := step word (λ _ n, n) word.

  Definition before (pr : gname * gname) (s : world * Z) :=
    (slot γ Export pr.1 (Stored Ticket) ∗ word pr.2 s.2 ∗ live s.1 None)%I.
  Definition after (pr : gname * gname) (s : world * Z) :=
    let t := write_back changed s in
    (slot γ Export pr.1 (Disposed Ticket) ∗ word pr.2 t.2 ∗ live t.1 None)%I.
  Definition dispose := step before (λ _ _, tt) after.

  Lemma dispose_update pr s : before pr s ==∗ after pr s.
  Proof.
    iIntros "([Hp Hroot] & [Hr _] & Hw)".
    iMod (ghost_var_update (Test,Stored (Scalar (write_back changed s).2))
      with "Hr") as "Hr".
    iMod (log_event γ η Release s.1 None None with "Hw") as "Hw".
    iMod (ghost_var_update (Export,Disposed Ticket) with "Hp") as "Hp".
    iMod (unpin γ η (note Release s.1) None with "Hroot Hw") as "Hw".
    rewrite /after /word /slot /write_back. by iFrame.
  Qed.


  Lemma read_available : realizable read_word.
  Proof. apply realize_step. by iIntros (r n) "$". Qed.
  Lemma dispose_available : realizable dispose.
  Proof. apply realize_step, dispose_update. Qed.

  Definition restored p q r how :=
    (slot γ Export p (Disposed Ticket) ∗ slot γ Optional q Unchanged ∗
      word r (observed changed how) ∗
      live (after_call how) (pending (saved how)))%I.

  Lemma finish_call p q r how (Φ : api_result Z nat -> iProp Σ) :
    slot γ Export p (match how with Add => Stored Ticket | _ => Disposed Ticket end) -∗
    slot γ Optional q Unchanged -∗ word r 1%Z -∗ live (finished how) (pending (status how)) -∗
    (restored p q r how -∗ Φ (saved how)) -∗
    match status how with
    | Raised e => Φ (Raised e)
    | Returned _ => run read_word r (λ old, run dispose (p,r) (λ _, Φ (Returned old)))
    end.
  Proof.
    iIntros "Hp Hq Hr Hw Hk".
    destruct how; try (iApply "Hk"; rewrite /restored; by iFrame).
    iApply (run_step word (λ _ n, n) word r 1%Z with "Hr").
    iIntros "Hr". iApply (run_step before (λ _ _, tt) after (p,r) (finished Add,1%Z)
      with "[Hp Hr Hw]"); first by iFrame.
    iIntros "(Hp & Hr & Hw)". iApply "Hk". rewrite /restored. by iFrame.
  Qed.

  Context {H F N C : Type}.
  Variable reference : H -> option nat -> iProp Σ.
  Variable name : F -> text -> iProp Σ.
  Variable table : N -> list text -> iProp Σ.
  Variable cursor : C -> list gname -> iProp Σ.

  Local Notation parser := (entry (C:=C) model live (held γ η) (slot γ) positional allowed
    reference name table tuple (Some dictionary) summary).
  Local Notation inputs := (header reference name table cursor).

  Definition client := consume parser read_word dispose.

  Theorem client_available p r : realizable (client p r).
  Proof.
    apply realize_consume; [apply machine_available|apply read_available|apply dispose_available].
  Qed.

  Theorem run_client h k f ns a p q r fmt how :
    matches_body bytes fmt ->
    inputs h k f ns a [p;q;r] fmt -∗ fresh (slot γ) specification [p;q;r] -∗
    live (start how) None -∗
    run (client p r) (h,k,f,ns,a,[p;q;r]) (λ result,
      ⌜result = saved how⌝ ∗ inputs h k f ns a [p;q;r] fmt ∗ restored p q r how).
  Proof.
    iIntros (Hfmt) "Hhead Hd Hw".
    iPoseProof (run_parser γ η reference name table cursor h k f ns a p q r fmt how Hfmt
      with "Hhead Hd Hw") as "H".
    iApply (run_wand with "H"). iIntros (actual) "(-> & Hhead & (Hp & Hq & Hr & _) & Hw)".
    iApply (finish_call p q r how (λ out,
      ⌜out = saved how⌝ ∗ inputs h k f ns a [p;q;r] fmt ∗ restored p q r how)%I
      with "Hp Hq Hr Hw"). iIntros "$". by iFrame.
  Qed.
End Consume.

Section Fresh.
  Context `{!objectsG Σ nat, !ghost_varG Σ (world * option nat * option nat),
    !ghost_varG Σ (field * cell_state value)}.

  Theorem consume_fresh changed how fmt :
    matches_body bytes fmt ->
    ⊢ |==> ∃ γ η p q r,
      ([∗ mset] x ∈ fixed, root γ x) ∗ restored γ η changed p q r how.
  Proof.
    iIntros (Hfmt).
    iApply (with_inputs how fmt (λ γ η p q r, restored γ η changed p q r how)).
    iIntros (γ η p q r) "Hh Hd Hw".
    iPoseProof (run_client γ η changed (argument γ) same same direct tuple dictionary fmt
      sparse_names tt p q r fmt how Hfmt with "Hh Hd Hw") as "H".
    iMod (client_available (C:=unit) γ η changed (argument γ) same same p r _ _
      with "H") as (actual) "(_ & $ & $)". done.
  Qed.
End Fresh.
