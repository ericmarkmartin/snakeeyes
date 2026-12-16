From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text ParseArgs ParseKeywords
  ParseUnits KeywordFinalizer KeywordFrames KeywordConsumer KeywordOmission.
From SnakeEyes.Iris Require Import Contract Ownership Realization ParseUnits KeywordMixed
  KeywordFrames KeywordFinalizer KeywordParticipant KeywordConsumer KeywordOmission ScalarStatus.

Section Checked.
  Context `{!objectsG Σ nat, !ghost_varG Σ (world * option nat * option nat),
    !ghost_varG Σ (field * cell_state value)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable changed : Z.
  Local Notation live := (runtime γ η).
  Local Notation check := (commit live (word γ) (-1)%Z).

  Lemma publish r old n : word γ r old ==∗ word γ r n.
  Proof.
    iIntros "[Hr _]". iMod (ghost_var_update (Test,Stored (Scalar n)) with "Hr") as "Hr".
    by iFrame.
  Qed.

  Context {H F N C : Type}.
  Variable reference : H -> option nat -> iProp Σ.
  Variable name : F -> text -> iProp Σ.
  Variable table : N -> list text -> iProp Σ.
  Variable cursor : C -> list gname -> iProp Σ.
  Local Notation main := (KeywordConsumer.client (C:=C) γ η changed reference name table).
  Local Notation omitted := (λ old provided,
    KeywordOmission.client (C:=C) γ η old changed provided reference name table).

  Definition client p r := check (main p r) r.
  Definition with_default old provided p r := check (omitted old provided p r) r.

  Theorem client_available p r : realizable (client p r).
  Proof. apply realize_commit; [apply publish|apply KeywordConsumer.client_available]. Qed.
  Theorem default_available old provided p r : realizable (with_default old provided p r).
  Proof. apply realize_commit; [apply publish|apply KeywordOmission.client_available]. Qed.

  Definition frame h k f ns a p q r kw fmt :=
    (KeywordMixed.header reference name table cursor h k f ns a [p;q;r] tuple kw fmt sparse_names ∗
      slot γ Export p (Disposed Ticket) ∗ slot γ Optional q Unchanged)%I.

  Theorem run_checked h k f ns a p q r fmt how :
    matches_body bytes fmt ->
    KeywordParticipant.header reference name table cursor h k f ns a [p;q;r] fmt -∗
    fresh (slot γ) specification [p;q;r] -∗ live (start how) None -∗
    run (client p r) (h,k,f,ns,a,[p;q;r]) (λ ok_flag,
      ⌜ok_flag = ok (saved how)⌝ ∗ word γ r 1%Z ∗
      live (after_call how) (pending (saved how)) ∗
      frame h k f ns a p q r (Some dictionary) fmt).
  Proof.
    iIntros (Hfmt) "Hargs Hd Hw".
    have Hflag : (encode_result id (observed changed how) (saved how)).1 = 1%Z.
    { by destruct how. }
    rewrite -Hflag.
    iApply (run_commit live (word γ) (-1)%Z (main p r) r _
      (after_call how) (observed changed how) (saved how) _).
    iPoseProof (KeywordConsumer.run_client γ η changed reference name table cursor
      h k f ns a p q r fmt how Hfmt with "Hargs Hd Hw") as "H".
    iApply (run_wand with "H"). iIntros (v) "($ & Hargs & Hp & Hq & $ & $)".
    rewrite /frame. by iFrame.
  Qed.

  Theorem run_default h k f ns a p q r old provided w fmt :
    count_of provided w = 0 -> matches_body bytes fmt ->
    KeywordMixed.header reference name table cursor h k f ns a [p;q;r]
      tuple (keywords_of provided) fmt sparse_names -∗
    slot γ Export p Unchanged -∗ slot γ Optional q Unchanged -∗ word γ r old -∗
    live w None -∗ run (with_default old provided p r) (h,k,f,ns,a,[p;q;r]) (λ ok_flag,
      ⌜ok_flag = true⌝ ∗ word γ r old ∗ live (note Release (issued_after w)) None ∗
      frame h k f ns a p q r (keywords_of provided) fmt).
  Proof.
    iIntros (Hcount Hfmt) "Hargs Hp Hq Hr Hw".
    iApply (run_commit live (word γ) (-1)%Z (omitted old provided p r) r _
      (note Release (issued_after w)) (write_back changed (issued_after w,old)).2
      (Returned old) _).
    iPoseProof (KeywordOmission.run_client γ η old changed provided reference name table cursor
      h k f ns a p q r w fmt Hcount Hfmt with "Hargs Hp Hq Hr Hw") as "H".
    iApply (run_wand with "H"). iIntros (v) "($ & Hargs & Hp & Hq & $ & $)".
    rewrite /frame. by iFrame.
  Qed.
End Checked.

Section Fresh.
  Context `{!objectsG Σ nat, !ghost_varG Σ (world * option nat * option nat),
    !ghost_varG Σ (field * cell_state value)}.

  (* Both calls return the same raw word from the inner routine. One
     restores that word after an overwrite. The other ignores it and
     preserves the pending comparison failure and the last flag store. *)
  Lemma same_word :
    encoded (-1)%Z (@Returned Z nat (-1)%Z) = encoded (-1)%Z (saved Probe) /\
    ok (@Returned Z nat (-1)%Z) <> ok (saved Probe).
  Proof. split; done. Qed.

  Theorem sentinel_success :
    ⊢ |==> ∃ γ η p q r,
      ([∗ mset] x ∈ fixed, root γ x) ∗
      slot γ Export p (Disposed Ticket) ∗ slot γ Optional q Unchanged ∗ word γ r (-1)%Z ∗
      runtime γ η (note Release (issued_after (start Add))) None.
  Proof.
    iApply (with_null (-1)%Z bytes (λ γ η p q r,
      slot γ Export p (Disposed Ticket) ∗ slot γ Optional q Unchanged ∗ word γ r (-1)%Z ∗
      runtime γ η (note Release (issued_after (start Add))) None)%I).
    iIntros (γ η p q r) "Hhead Hp Hq Hr Hw".
    iPoseProof (run_default γ η 91%Z (optional γ) same same direct
      (Some tuple) None bytes sparse_names tt p q r (-1)%Z false (start Add) bytes eq_refl (or_introl eq_refl)
      with "Hhead Hp Hq Hr Hw") as "H".
    iMod (default_available (C:=unit) γ η 91%Z (optional γ) same same (-1)%Z false p r _ _
      with "H") as (result) "(%Hresult & $ & $ & $ & $ & $)". done.
  Qed.

  Theorem sentinel_error :
    ⊢ |==> ∃ γ η p q r,
      ([∗ mset] x ∈ fixed, root γ x) ∗
      slot γ Export p (Disposed Ticket) ∗ slot γ Optional q Unchanged ∗ word γ r 1%Z ∗
      runtime γ η (after_call Probe) (Some comparison_error).
  Proof.
    iApply (with_inputs Probe bytes (λ γ η p q r,
      slot γ Export p (Disposed Ticket) ∗ slot γ Optional q Unchanged ∗ word γ r 1%Z ∗
      runtime γ η (after_call Probe) (Some comparison_error))%I).
    iIntros (γ η p q r) "Hhead Hd Hw".
    iPoseProof (run_checked γ η 91%Z (argument γ) same same direct tuple dictionary
      bytes sparse_names tt p q r bytes Probe (or_introl eq_refl) with "Hhead Hd Hw") as "H".
    iMod (client_available (C:=unit) γ η 91%Z (argument γ) same same p r _ _
      with "H") as (result) "(%Hresult & $ & $ & $ & $ & $)". done.
  Qed.
End Fresh.
