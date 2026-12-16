From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text TupleView ParseArgs ParseKeywords
  ParseUnits SparsePinned KeywordCode KeywordScan KeywordEvaluate KeywordFinalizer KeywordFrames
  KeywordConsumer KeywordOmission.
From SnakeEyes.Iris Require Import Contract Realization Ownership StateStep ParseUnits KeywordEvaluate
  KeywordMixed KeywordReader KeywordFrames KeywordFinalizer KeywordParticipant KeywordConsumer
  InitialSlots.

Definition view provided :=
  KeywordReader.view tuple (keywords_of provided) (arguments provided).

Lemma only_profile {D} (p q r : D) w fmt provided :
  count_of provided w = 0 -> matches_body bytes fmt ->
  profile (view provided) (units model) operations allowed 3 specification [p;q;r]
    w limits fmt sparse_names tuple (keywords_of provided) [exporter] 0.
Proof.
  intros Hcount Hfmt. split.
  - exact (proj1 (sample_profile p q r Add fmt Hfmt)).
  - split; first done. split; first done. split; last apply none_safe.
    by rewrite /view /KeywordReader.view /arguments tuple_exporter Hcount.
Qed.

Definition seed (old : Z) a (_ : gname) : cell_state value :=
  match a with Test => Stored (Scalar old) | _ => Unchanged end.

Section Entry.
  Context `{!objectsG Σ nat, !ghost_varG Σ (world * option nat * option nat),
    !ghost_varG Σ (field * cell_state value)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable old changed : Z.
  Variable provided : bool.

  Local Notation live := (runtime γ η).
  Local Notation cells := (initialized (slot γ) (seed old)).

  Lemma ready : prepare (slot γ) (seed old).
  Proof.
    iIntros (a d) "[Hd _]".
    iMod (ghost_var_update (a,Unchanged) with "Hd") as "Hd".
    iModIntro. iSplitL "Hd"; first by iFrame.
    iIntros "[Hd _]". iMod (ghost_var_update (a,seed old a d) with "Hd") as "Hd".
    by destruct a; iFrame.
  Qed.

  Context {H F N C : Type}.
  Variable reference : H -> option nat -> iProp Σ.
  Variable name : F -> text -> iProp Σ.
  Variable table : N -> list text -> iProp Σ.
  Variable cursor : C -> list gname -> iProp Σ.

  Local Notation dict := (keywords_of provided).
  Local Notation parser := (entry (C:=C) model live (held γ η) cells positional allowed
    reference name table tuple dict (arguments provided)).
  Local Notation hdr := (KeywordMixed.header reference name table cursor).
  Definition client := consume parser (read_word γ) (dispose γ η changed).

  Theorem client_available p r : realizable (client p r).
  Proof.
    apply realize_consume; [|apply read_available|apply dispose_available].
    apply entry_available. apply transfer; [exact ready|apply primitive_updates].
  Qed.

  Theorem run_parser h k f ns a p q r w fmt :
    count_of provided w = 0 -> matches_body bytes fmt ->
    hdr h k f ns a [p;q;r] tuple dict fmt sparse_names -∗
    slot γ Export p Unchanged -∗ slot γ Optional q Unchanged -∗ word γ r old -∗
    live w None -∗ run parser (h,k,f,ns,a,[p;q;r]) (λ out,
      ⌜out = untouched⌝ ∗ hdr h k f ns a [p;q;r] tuple dict fmt sparse_names ∗
      slot γ Export p (Stored Ticket) ∗ slot γ Optional q Unchanged ∗ word γ r old ∗
      live (issued_after w) None).
  Proof.
    iIntros (Hcount Hfmt) "Hhead Hp Hq Hr Hw".
    iPoseProof (entry_spec model live (held γ η) cells positional allowed reference
      name table cursor tuple dict (arguments provided) 3 supported_fields) as "#Hapi".
    { intros s. rewrite /arguments tuple_exporter. repeat constructor. }
    iPoseProof ("Hapi" $! h k f ns a [p;q;r] specification w limits fmt sparse_names tuple
      dict [exporter] 0 with "[] Hhead [Hp Hq Hr] Hw") as "H".
    - iPureIntro. by apply only_profile.
    - by iFrame.
    - iApply (run_wand with "H"). iIntros (out) "[Hhead H]".
      iDestruct "H" as (after Hparse) "[Hd Hw]".
      apply (none_exact w) in Hparse as [-> ->].
      iDestruct "Hd" as "(Hp & Hq & Hr & _)". by iFrame.
  Qed.

  Definition closed_call p q r w :=
    let last := write_back changed (issued_after w,old) in
    (slot γ Export p (Disposed Ticket) ∗ slot γ Optional q Unchanged ∗
      word γ r last.2 ∗ live last.1 None)%I.

  Theorem run_client h k f ns a p q r w fmt :
    count_of provided w = 0 -> matches_body bytes fmt ->
    hdr h k f ns a [p;q;r] tuple dict fmt sparse_names -∗
    slot γ Export p Unchanged -∗ slot γ Optional q Unchanged -∗ word γ r old -∗
    live w None -∗ run (client p r) (h,k,f,ns,a,[p;q;r]) (λ out,
      ⌜out = Returned old⌝ ∗ hdr h k f ns a [p;q;r] tuple dict fmt sparse_names ∗
      closed_call p q r w).
  Proof.
    iIntros (Hcount Hfmt) "Hhead Hp Hq Hr Hw".
    iPoseProof (run_parser h k f ns a p q r w fmt Hcount Hfmt
      with "Hhead Hp Hq Hr Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "(-> & Hhead & Hp & Hq & Hr & Hw)".
    iApply (run_step (word γ) (λ _ n, n) (word γ) r old with "Hr").
    iIntros "Hr". iApply (run_step (before γ η) (λ _ _, tt) (after γ η changed)
      (p,r) (issued_after w,old) with "[Hp Hr Hw]"); first by iFrame.
    iIntros "(Hp & Hr & Hw)". rewrite /closed_call. by iFrame.
  Qed.
End Entry.

Section Fresh.
  Context `{!objectsG Σ nat, !ghost_varG Σ (world * option nat * option nat),
    !ghost_varG Σ (field * cell_state value)}.

  Definition optional γ (h x : option nat) :=
    match h with Some obj => argument γ obj x | None => ⌜x = None⌝%I end.

  Definition null_inputs γ p q r fmt :=
    KeywordMixed.header (optional γ) same same direct (Some tuple) None fmt sparse_names
      tt [p;q;r] tuple None fmt sparse_names.

  Theorem with_null old fmt
      (Φ : object_names -> gname -> gname -> gname -> gname -> iProp Σ) :
    (∀ γ η p q r, null_inputs γ p q r fmt -∗ slot γ Export p Unchanged -∗
      slot γ Optional q Unchanged -∗ word γ r old -∗ runtime γ η (start Add) None ==∗
        null_inputs γ p q r fmt ∗ Φ γ η p q r) -∗
    |==> ∃ γ η p q r, ([∗ mset] x ∈ fixed, root γ x) ∗ Φ γ η p q r.
  Proof.
    iIntros "Hrun". iApply (with_inputs Add fmt Φ).
    iIntros (γ η p q r) "(Ht & Hd & Hf & Hn & Hcursor) (Hp & Hq & [Hr _] & _) Hw".
    iMod (ghost_var_update (Test,Stored (Scalar old)) with "Hr") as "Hr".
    iMod ("Hrun" $! γ η p q r with "[Ht Hf Hn Hcursor] Hp Hq [Hr] Hw")
      as "((Ht & _ & Hf & Hn & Hcursor) & $)".
    - rewrite /null_inputs /KeywordMixed.header /optional. by iFrame.
    - by iFrame.
    - rewrite /KeywordParticipant.header /KeywordMixed.header /optional. by iFrame.
  Qed.

  (* The graph contains a nonempty dictionary. The null argument means
     that this parser must leave it and its predicate alone. *)
  Theorem null_fresh (old : Z) changed fmt :
    matches_body bytes fmt ->
    ⊢ |==> ∃ γ η p q r,
      ([∗ mset] x ∈ fixed, root γ x) ∗
      slot γ Export p (Disposed Ticket) ∗ slot γ Optional q Unchanged ∗ word γ r changed ∗
      runtime γ η (note Release (issued_after (start Add))) None.
  Proof.
    iIntros (Hfmt).
    iApply (with_null old fmt (λ γ η p q r, closed_call γ η old changed p q r (start Add))).
    iIntros (γ η p q r) "Hhead Hp Hq Hr Hw".
    iPoseProof (run_client γ η old changed false (optional γ) same same direct
      (Some tuple) None fmt sparse_names tt p q r (start Add) fmt eq_refl Hfmt
      with "Hhead Hp Hq Hr Hw") as "H".
    iMod (client_available (C:=unit) γ η old changed false (optional γ) same same p r _ _
      with "H") as (result) "(_ & $ & $)". done.
  Qed.
End Fresh.
