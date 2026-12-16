From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text ParseArgs ParseKeywords ParseUnits
  ParseSparse KeywordCode KeywordStable KeywordScan KeywordSchedule KeywordStableMixed.
From SnakeEyes.Iris Require Import Contract ParseUnits ParseSparse KeywordMachine
  KeywordRollback KeywordMixed.

(* Stable and dynamic parsing have a common interpreter. Its private
   stable cursor is introduced by the header and closed at the end of
   the call. The externally visible contract quantifies only over W. *)
Section Contracts.
  Context {Σ : gFunctors} {W O A Y E H F N C D : Type}.
  Variable kw : keyword_model W O E.
  Variable m : unit_model W O A Y E.
  Variable permit : A -> O -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable reference : H -> option O -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.
  Variable name : F -> text -> iProp Σ.
  Variable table : N -> list text -> iProp Σ.
  Variable cursor : C -> list D -> iProp Σ.
  Local Notation call := (ParseSparse.arguments H F N C D).
  Local Notation entry := (binding Σ call (answer Y E)).

  Definition profile count p us (ds : list D) bytes names arg dict w :=
    valid kw m permit p us bytes names arg dict w /\
    length us = count /\ length ds = count.

  Definition stable_spec count (api : entry) :=
    (□ ∀ h k f ns c ds p us bytes names arg dict w,
      ⌜profile count p us ds bytes names arg dict w⌝ -∗
      reference h arg -∗ reference k dict -∗ name f bytes -∗ table ns names -∗ cursor c ds -∗
      fresh slot us ds -∗ runtime w None -∗ run api (h,k,f,ns,c,ds) (λ r,
        reference h arg ∗ reference k dict ∗ name f bytes ∗ table ns names ∗ cursor c ds ∗
        result_post runtime slot (parsed kw m p us names arg dict) us ds w r))%I.

  Lemma profile_exact count p us ds bytes names arg dict w :
    profile count p us ds bytes names arg dict w <->
    ParseSparse.profile kw m permit count p us ds bytes names arg dict w.
  Proof. by rewrite /profile /ParseSparse.profile valid_exact. Qed.

  Lemma result_exact p us ds names arg dict w r :
    length names = length us ->
    result_post runtime slot (parsed kw m p us names arg dict) us ds w r ⊣⊢
    result_post runtime slot (ParseSparse.parse kw m p us names arg dict) us ds w r.
  Proof.
    intros Hlen. rewrite /result_post.
    apply bi.exist_proper. intros after. by rewrite (parse_exact _ _ _ _ _ _ _ _ _ _ Hlen).
  Qed.

  Theorem contract_exact count api :
    keyword_spec kw m permit runtime reference slot name table cursor count api ⊣⊢
    stable_spec count api.
  Proof.
    iSplit; iIntros "#H !>" (h k f ns c ds p us bytes names arg dict w Hvalid)
      "Hh Hk Hf Hns Hc Hd Hw".
    - apply profile_exact in Hvalid.
      iPoseProof ("H" $! h k f ns c ds p us bytes names arg dict w
        with "[//] Hh Hk Hf Hns Hc Hd Hw") as "Hapi".
      destruct Hvalid as [((Hlen & _ & [Hnames _] & _) & _) _].
      iApply (run_wand with "Hapi"). iIntros (r) "($ & $ & $ & $ & $ & Hret)".
      rewrite result_exact; [done|by rewrite Hnames].
    - apply profile_exact in Hvalid.
      iPoseProof ("H" $! h k f ns c ds p us bytes names arg dict w
        with "[//] Hh Hk Hf Hns Hc Hd Hw") as "Hapi".
      destruct Hvalid as [((Hlen & _ & [Hnames _] & _) & _) _].
      iApply (run_wand with "Hapi"). iIntros (r) "($ & $ & $ & $ & $ & Hret)".
      rewrite -result_exact; [done|by rewrite Hnames].
  Qed.

  Context {T : Type}.
  Variable read : binding Σ call (code O).
  Variable ops : H -> H -> services Σ O T D Y E.

  (* The choice of a permitted fault is internal to reading the
     header. It is retained by the scan's private state. The caller
     neither chooses it nor has to know the final dictionary cursor. *)
  Definition starts count :=
    (□ ∀ h k f ns c ds p us bytes names arg dict w,
      ⌜profile count p us ds bytes names arg dict w⌝ -∗
      reference h arg -∗ reference k dict -∗ name f bytes -∗ table ns names -∗ cursor c ds -∗
      runtime w None -∗ run read (h,k,f,ns,c,ds) (λ task,
        name f bytes ∗ table ns names ∗ cursor c ds ∗
        ∃ index state held eligible,
          ⌜permitted kw w index ∧ task = (setup kw p names arg dict w index).1 ∧
            admissible eligible task⌝ ∗
          supports (lifted m) (machine kw) state slot held eligible (allowed permit) (ops h k) ∗
          state (w,(setup kw p names arg dict w index).2) None ∗
          (∀ after last err, state (after,last) err -∗
            reference h arg ∗ reference k dict ∗ runtime after err)))%I.

  Theorem implement_stable count :
    starts count -∗ keyword_spec kw m permit runtime reference slot name table cursor
      count (implementation read ops).
  Proof.
    rewrite contract_exact.
    iIntros "#Hstart !>" (h k f ns c ds p us bytes names arg dict w Hok)
      "Hh Hk Hf Hns Hc Hd Hw".
    iPoseProof ("Hstart" $! h k f ns c ds p us bytes names arg dict w
      with "[//] Hh Hk Hf Hns Hc Hw") as "H".
    iApply (run_wand with "H"). iIntros (task) "(Hf & Hns & Hc & H)".
    iDestruct "H" as (index state held eligible (Hperm & -> & Ha)) "(Hs & Hw & Hclose)".
    destruct Hok as [Hvalid [<- Hlen]].
    have Hspace := enough_units kw m permit p us bytes names arg dict w index Hvalid.
    destruct Hvalid as (_ & _ & Hsafe).
    iPoseProof (run_execute (lifted m) (machine kw) state slot held eligible (allowed permit)
      (ops h k) _ us ds _ Ha Hlen Hspace (Hsafe index Hperm)
      with "Hs Hd Hw") as "H".
    iApply (run_wand with "H"). iIntros (r) "H".
    iDestruct "H" as ([after last] Hscan) "[Hd Hw]".
    iDestruct ("Hclose" with "Hw") as "(Hh & Hk & Hw)".
    iFrame "Hh Hk Hf Hns Hc". iExists after. iFrame. iPureIntro. by exists index,last.
  Qed.
End Contracts.
