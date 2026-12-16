From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text ParseArgs ParseUnits ParseSparse
  KeywordCode KeywordScan.
From SnakeEyes.Iris Require Import Contract Realization ParseUnits ParseSparse
  KeywordMachine KeywordRollback.

(* The header fixes the tuple contents and a dictionary count. It does
   not promise that future lookups return any of the original values. *)
Section API.
  Context {Σ : gFunctors} {W O A Y E H F N C D : Type}.
  Variable view : W -> O -> option O -> list O -> nat -> Prop.
  Variable m : unit_model W O A Y E.
  Variable ctrl : O -> option O -> control W O E.
  Variable permit : A -> O -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable reference : H -> option O -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.
  Variable name : F -> text -> iProp Σ.
  Variable table : N -> list text -> iProp Σ.
  Variable cursor : C -> list D -> iProp Σ.
  Local Notation input := (ParseSparse.arguments H F N C D).
  Local Notation entry := (binding Σ input (answer Y E)).

  Definition profile n us (ds : list D) w p bytes names t kw xs count :=
    format_ok m p us bytes names /\ length us = n /\ length ds = n /\
    view w t kw xs count /\ safe m (ctrl t kw) permit (compile p names xs count) us w.

  Definition header h k f ns a ds t kw bytes names :=
    (reference h (Some t) ∗ reference k kw ∗ name f bytes ∗ table ns names ∗ cursor a ds)%I.

  Definition mixed_spec n (api : entry) :=
    (□ ∀ h k f ns a ds us w p bytes names t kw xs count,
       ⌜profile n us ds w p bytes names t kw xs count⌝ -∗
       header h k f ns a ds t kw bytes names -∗ fresh slot us ds -∗ runtime w None -∗
       run api (h,k,f,ns,a,ds) (λ r, header h k f ns a ds t kw bytes names ∗
         result_post runtime slot (parse m (ctrl t kw) (compile p names xs count) us)
           us ds w r))%I.

  (* The external handles and the interpreter's temporary handles may
     have different representations. *)
  Context {T : Type}.
  Variable read : binding Σ input (code O).
  Variable ops : H -> H -> services Σ O T D Y E.

  Definition implementation : entry.
  Proof.
    refine {| run := λ arg Φ, let '(h,k,_,_,_,ds) := arg in
      run read arg (λ task, run (execute (ops h k) task) ds Φ) |}.
    iIntros ([[[[[h k] f] ns] a] ds] Φ Ψ) "H Hk".
    iApply (run_wand with "H"). iIntros (task) "H".
    by iApply (run_wand with "H Hk").
  Defined.

  Definition reads n :=
    (□ ∀ h k f ns a ds us w p bytes names t kw xs count,
       ⌜profile n us ds w p bytes names t kw xs count⌝ -∗
       header h k f ns a ds t kw bytes names -∗ runtime w None -∗
       run read (h,k,f,ns,a,ds) (λ task, ⌜task = compile p names xs count⌝ ∗
         header h k f ns a ds t kw bytes names ∗ runtime w None))%I.

  (* The parser can access the tuple and dictionary roots across
     callbacks and cleanup, irrespective of which entries changed. *)
  Definition active h k t kw w err :=
    (reference h (Some t) ∗ reference k kw ∗ runtime w err)%I.

  Definition implements :=
    (□ ∀ h k w t kw xs count, ⌜view w t kw xs count⌝ -∗
      ∃ held eligible, ⌜Forall eligible xs⌝ ∗
        supports m (ctrl t kw) (active h k t kw) slot held eligible permit (ops h k))%I.

  Theorem implement_mixed n :
    reads n -∗ implements -∗ mixed_spec n implementation.
  Proof.
    iIntros "#Hread #Himpl !>" (h k f ns a ds us w p bytes names t kw xs count Hok)
      "Hargs Hd Hw".
    iPoseProof ("Hread" $! h k f ns a ds us w p bytes names t kw xs count
      with "[//] Hargs Hw") as "H".
    destruct Hok as ((Harity & _ & [Hnames _] & _) & <- & Hlen & Hview & Hsafe).
    iDestruct ("Himpl" $! h k w t kw xs count with "[//]") as (held eligible Hall) "Hsvc".
    iApply (run_wand with "H"). iIntros (task) "(-> & (Hh & Hk & Hf & Hns & Hc) & Hw)".
    have Hspace := enough p names xs count. rewrite Hnames Harity in Hspace.
    iPoseProof (run_execute m (ctrl t kw) (active h k t kw) slot held eligible
      permit (ops h k) _ us ds w (compile_inputs eligible p names xs count Hall)
      Hlen Hspace Hsafe with "Hsvc Hd [Hh Hk Hw]") as "H"; first by iFrame.
    iApply (run_wand with "H"). iIntros (r) "H".
    iDestruct "H" as (after Hrun) "(Hd & Hh & Hk & Hw)".
    rewrite /header. iSplitL "Hh Hk Hf Hns Hc"; first by iFrame.
    iExists after. by iFrame.
  Qed.

  Theorem realize_implementation :
    realizable read -> (forall h k, available (ops h k)) -> realizable implementation.
  Proof.
    iIntros (Hr Ho [[[[[h k] f] ns] a] ds] Φ) "H".
    iMod (Hr (h,k,f,ns,a,ds) _ with "H") as (task) "H".
    by iApply (realize_execute (ops h k) task (Ho h k) ds Φ).
  Qed.
End API.
