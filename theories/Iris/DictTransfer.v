From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectLoop DictTransfer.
From SnakeEyes.Iris Require Import Contract Effects Keyed Publication Loop EffectLoop
  BoundedLoop Realization BoundedEffect.

Section Transfer.
  Context `{Σ : gFunctors} {W O H E : Type}.
  Variable view : dictionary_view W O H.
  Variable insert : O -> O -> H -> effect W unit E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable admitted : W -> O -> O -> Prop.
  Variable allowed : W -> O -> O -> H -> Prop.
  Local Notation pair := (O * O)%type.
  Local Notation item := (option (Z * O * H))%type.
  Local Notation state := (pair * Z)%type.
  Local Notation result := (api_result unit E).
  Local Notation loan := (logical_handle hold).
  Local Notation current := (active view insert admitted).
  Local Notation ok := (valid admitted).
  Local Notation action := (DictTransfer.step view insert).
  Local Notation rank := (DictTransfer.budget view).
  Local Notation inputs := (λ a : pair, hold a.1 ∗ hold a.2)%I.
  Local Notation correct := (iteration_spec runtime inputs ok initial action).

  Variable read : binding Σ (O * Z) item.
  Variable put : binding Σ (O * O * H) result.

  Definition pinned (answer : item) : iProp Σ :=
    match answer with Some (_,key,_) => hold key | None => emp%I end.

  (* The key is pinned immediately after reading the borrowed cell.
     A comparison can then delete it from the dictionary safely. *)
  Definition read_spec : iProp Σ :=
    (□ ∀ x src pos w, ⌜current (x,src) pos w⌝ -∗ hold src -∗ runtime w None -∗
      run read (src,pos) (λ answer,
        ⌜answer = next view w src pos⌝ ∗ pinned answer ∗ hold src ∗ runtime w None))%I.

  Definition insert_spec : iProp Σ :=
    (□ ∀ x key h w, ⌜allowed w x key h⌝ -∗ hold x -∗ hold key -∗ runtime w None -∗
      run_effect runtime put (x,key,h) (insert x key h) w (λ _ _, hold x))%I.

  Definition admissible := forall x src pos w j key h,
    current (x,src) pos w -> next view w src pos = Some (j,key,h) -> allowed w x key h.

  Definition entry : binding Σ state (api_result (Z + unit) E).
  Proof.
    refine {| run := λ a Φ, run read (a.1.2,a.2) (λ item,
      match item with
      | None => Φ (Returned (inr tt))
      | Some (j,key,h) => run put (a.1.1,key,h) (λ out, match out with
        | Returned _ => Φ (Returned (inl j))
        | Raised e => Φ (Raised e)
        end)
      end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand read with "H").
    iIntros ([[[j key] h]|]) "H"; last by iApply "Hk".
    iApply (run_wand put with "H"). iIntros ([[]|e]) "H"; by iApply "Hk".
  Defined.

  Lemma entry_correct :
    admissible -> read_spec -∗ insert_spec -∗
    step_spec runtime inputs ok initial action entry.
  Proof.
    iIntros (Huse) "#Hread #Hput !>". iIntros ([x src] pos w Hactive) "[Hx Hsrc] Hw".
    iApply (run_wand read with "(Hread [//] Hsrc Hw)").
    iIntros (answer) "(-> & Hkey & Hsrc & Hw)".
    destruct (next view w src pos) as [[[j key] h]|] eqn:Hnext.
    - have Hok := Huse x src pos w j key h Hactive Hnext.
      iApply (run_wand put with "(Hput [//] Hx Hkey Hw)"). iIntros ([[]|e]) "H".
      + iDestruct "H" as (mid Hput) "[Hx Hw]". iExists mid. iFrame. iPureIntro.
        rewrite /action /DictTransfer.step /= Hnext. by exists (Returned tt),mid.
      + iDestruct "H" as (mid Hput) "[Hx Hw]". iExists mid. iFrame. iPureIntro.
        rewrite /action /DictTransfer.step /= Hnext. by exists (Raised e),mid.
    - iExists w. iFrame. iPureIntro. by rewrite /action /DictTransfer.step /= Hnext.
  Qed.

  Definition transfer_spec := keyed_spec runtime loan loan admitted (transfer view insert).

  Lemma as_keyed body : correct body -∗ transfer_spec body.
  Proof.
    iIntros "#Hbody !>" (p q x src w Hvalid) "[-> Hx] [-> Hsrc] Hw".
    iPoseProof ("Hbody" $! (x,src) w with "[//] [Hx Hsrc] Hw") as "H"; first by iFrame.
    iApply (run_wand body with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "([Hx Hsrc] & Hw)". iExists after. by iFrame.
  Qed.

  Lemma guarded begin body :
    admissible ->
    start_spec runtime inputs ok initial begin -∗ read_spec -∗ insert_spec -∗
    unfolds_loop (iteration entry) body -∗ transfer_spec (initialized begin body).
  Proof.
    iIntros (Huse) "#Hbegin #Hread #Hput #Hbody".
    iPoseProof (entry_correct Huse with "Hread Hput") as "#Hstep".
    iApply as_keyed. by iApply (implement_iteration _ _ _ _ _ _ _ _ with "Hbegin Hstep Hbody").
  Qed.

  Lemma bounded begin fallback :
    admissible -> nonexpanding view insert admitted ->
    budget runtime inputs ok initial rank begin -∗ read_spec -∗ insert_spec -∗
    transfer_spec (counted begin entry fallback).
  Proof.
    iIntros (Huse Hbound) "#Hbegin #Hread #Hput".
    iPoseProof (entry_correct Huse with "Hread Hput") as "#Hstep".
    have Hrank : ranked ok initial action rank.
    { intros a pos w j mid. exact (DictTransfer.decreases view insert admitted a pos w j mid Hbound). }
    iApply as_keyed.
    by iApply (implement_counted _ _ _ _ _ _ _ _ _ Hrank with "Hbegin Hstep").
  Qed.

  Lemma realize_entry :
    realizable read -> realizable put -> realizable entry.
  Proof.
    iIntros (Hread Hput [[x src] pos] Φ) "H".
    iMod (Hread (src,pos) _ with "H") as ([[[j key] h]|]) "H".
    - iMod (Hput (x,key,h) _ with "H") as ([[]|e]) "H".
      + by iExists (Returned (inl j)).
      + by iExists (Raised e).
    - by iExists (Returned (inr tt)).
  Qed.

  Lemma realize_bounded begin fallback :
    realizable read -> realizable put -> realizable begin -> realizable fallback ->
    realizable (counted begin entry fallback).
  Proof.
    intros Hread Hput Hbegin Hfallback.
    exact (realize_counted _ _ _ Hbegin (realize_entry Hread Hput) Hfallback).
  Qed.
End Transfer.
