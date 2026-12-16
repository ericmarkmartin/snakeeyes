From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text ParseArgs ArgumentSlots KeywordCode KeywordFlow.
From SnakeEyes.Iris Require Import Contract ArgumentSlots KeywordCode.

Module K := SnakeEyes.Runtime.KeywordFlow.
Section Services.
  Context {Σ : gFunctors} {W O E P V : Type}.
  Variable m : operations W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable cell : P -> V -> iProp Σ.
  Variable encode : W * O -> V.
  (* An occupied state includes the temporary itself. Implementations
     can track an exact multiset of roots while the reference is held. *)
  Variable held : W -> O -> iProp Σ.
  Variable eligible : O -> Prop.
  Variable svc : services Σ O E P.
  Local Notation slots := (cells cell).
  Local Notation action := (W -> record W O E -> W -> Prop).
  Local Notation status_code := (api_result unit E).
  Local Notation entry := (binding Σ (list P) status_code).
  Implicit Types (step : action) (next : entry).

  (* Calls that can reenter get a loan of both the processed prefix
     (most recent first) and the remaining cells. They may inspect
     initialized words, and must return those resources intact. *)
  Definition acquired w (answer : api_result (option O) E) : iProp Σ :=
    match answer with Returned (Some x) => held w x
    | _ => runtime w (pending_error answer) end.

  Definition can_pin :=
    (□ ∀ x w, ⌜eligible x⌝ -∗ runtime w None -∗ run (pin svc) x (λ actual,
        ⌜actual = x⌝ ∗ held w x))%I.
  Definition can_probe :=
    (□ ∀ key w pre seen ps old, runtime w None -∗ slots pre seen -∗ slots ps old -∗
      run (probe svc) key (λ answer, ∃ mid,
        ⌜lookup_key m key w answer mid⌝ ∗ acquired mid answer ∗
        slots pre seen ∗ slots ps old))%I.
  Definition can_write :=
    (□ ∀ x w p v, held w x -∗ cell p v -∗
      run (store svc) (p,x) (λ _, held (published m x w) x ∗ cell p (encode (w,x))))%I.
  Definition can_release :=
    (□ ∀ x w pre seen ps old, held w x -∗ slots pre seen -∗ slots ps old -∗
      run (release svc) x (λ _, ∃ fresh, ⌜K.release m x w fresh⌝ ∗ runtime fresh None ∗
        slots pre seen ∗ slots ps old))%I.
  Definition can_signal :=
    (□ ∀ why w pre seen ps old, runtime w None -∗ slots pre seen -∗ slots ps old -∗
      run (signal svc) why (λ e, ∃ after, ⌜diagnose m why w e after⌝ ∗ runtime after (Some e) ∗
        slots pre seen ∗ slots ps old))%I.
  Definition supports :=
    (can_pin ∗ can_probe ∗ can_write ∗ can_release ∗ can_signal)%I.

  Definition post step w ps old (answer : status_code) :=
    (∃ r after, ⌜step w r after ∧ status r = answer⌝ ∗
       runtime after (pending_error answer) ∗ slots ps (patch encode old (writes r)))%I.

  Definition satisfies step n next :=
    (∀ w pre seen ps old, ⌜n <= length ps⌝ -∗
      runtime w None -∗ slots pre seen -∗ slots ps old -∗
      run next ps (λ answer, slots pre seen ∗ post step w ps old answer))%I.

  Lemma run_skip step n next :
    satisfies step n next -∗ satisfies (λ w out after,
      exists tail, step w tail after /\ out = prepend None tail) (S n) (skip next).
  Proof.
    iIntros "H" (w pre seen [|p ps] [|v vs] Hlen); simpl in Hlen; try lia.
    - by iIntros "_ _ []".
    - iIntros "Hw Hb [Hp Hps]".
      iPoseProof ("H" $! w (p::pre) (v::seen) ps vs with "[] Hw [Hp Hb] Hps") as "Hr";
        [iPureIntro; lia|by iFrame|].
      iApply (run_wand next with "Hr").
      iIntros (answer) "[[Hp Hb] H]". iFrame "Hb".
      iDestruct "H" as (r after [Hstep Hstatus]) "[Hw Hps]".
      iExists (prepend None r),after. iFrame. iPureIntro. split; last done. by exists r.
  Qed.

  Lemma run_temporary step n next (keep : bool) x w pre seen ps old :
    (if keep then S n else n) <= length ps ->
    can_write -∗ can_release -∗ satisfies step n next -∗
    held w x -∗ slots pre seen -∗ slots ps old -∗
    run (temporary svc keep x next) ps (λ answer, slots pre seen ∗
      post (K.temporary m keep x step) w ps old answer)%I.
  Proof.
    iIntros (Hlen) "#Hwrite #Hrelease Hnext Hx Hb Hps".
    destruct keep.
    - destruct ps as [|p ps]; simpl in Hlen; first lia.
      destruct old as [|v vs]; first by iDestruct "Hps" as "[]".
      iDestruct "Hps" as "[Hp Hps]".
      iApply (run_wand with "(Hwrite Hx Hp)"). iIntros (_) "[Hx Hp]".
      iPoseProof ("Hrelease" $! x _ (p::pre) (encode (w,x)::seen) ps vs
        with "Hx [Hp Hb] Hps") as "Hr"; first by iFrame.
      iApply (run_wand with "Hr"). iIntros (_) "H".
      iDestruct "H" as (fresh Hdrop) "(Hw & Hb & Hps)".
      iApply (run_wand next with "(Hnext [] Hw Hb Hps)"); first by iPureIntro; lia.
      iIntros (answer) "[[Hp Hb] H]". iFrame "Hb".
      iDestruct "H" as (r after [Hstep Hstatus]) "[Hw Hps]".
      iExists (prepend (Some (w,x)) r),after. iFrame.
      iPureIntro. split; last done. by exists fresh,r.
    - iApply (run_wand with "(Hrelease Hx Hb Hps)"). iIntros (_) "H".
      iDestruct "H" as (fresh Hdrop) "(Hw & Hb & Hps)".
      iApply (run_wand next with "(Hnext [] Hw Hb Hps)"); first done.
      iIntros (answer) "[Hb H]". iFrame "Hb".
      iDestruct "H" as (r after [Hstep Hstatus]) "[Hw Hps]".
      iExists r,after. iFrame. iPureIntro. split; last done. by exists fresh,r.
  Qed.

  Theorem interpret_correct task :
    admissible eligible task -> supports -∗
    satisfies (K.run m task) (space task) (interpret svc task).
  Proof.
    iIntros (Hall) "#Hsvc".
    iDestruct "Hsvc" as "(#Hpin & #Hprobe & #Hwrite & #Hrelease & #Hsignal)".
    induction task as [|why|x rest IH|rest IH|key keep miss Hmiss hit Hhit];
      cbn [K.run space interpret].
    - iIntros (w pre seen ps old _) "Hw Hb Hps". iFrame "Hb".
      iExists (accepted []),w. by iFrame.
    - iIntros (w pre seen ps old _) "Hw Hb Hps".
      iApply (run_wand with "(Hsignal Hw Hb Hps)"). iIntros (e) "H".
      iDestruct "H" as (after Hwhy) "(Hw & Hb & Hps)". iFrame "Hb".
      iExists (rejected e),after. iFrame. iPureIntro. split; last done. by exists e.
    - destruct Hall as [Hx Hall]. iIntros (w pre seen ps old Hlen) "Hw Hb Hps".
      iApply (run_wand with "(Hpin [] Hw)"); first done.
      iIntros (actual) "[-> Hx]".
      iApply (run_temporary _ _ _ true x w pre seen ps old Hlen with
        "Hwrite Hrelease [] Hx Hb Hps"). by apply IH.
    - iApply run_skip. by apply IH.
    - destruct Hall as [Hm Hh]. iIntros (w pre seen ps old Hlen) "Hw Hb Hps".
      iApply (run_wand with "(Hprobe Hw Hb Hps)"). iIntros (reply) "H".
      iDestruct "H" as (mid Hget) "(Hw & Hb & Hps)".
      destruct reply as [[x|]|e].
      + iPoseProof (run_temporary (K.run m hit) (space hit) (interpret svc hit)
          keep x mid pre seen ps old with "Hwrite Hrelease [] Hw Hb Hps") as "H";
          [lia|by apply Hhit|].
        iApply (run_wand with "H"). iIntros (answer) "[Hb H]". iFrame "Hb".
        iDestruct "H" as (r after [Htemp Hstatus]) "[Hw Hps]".
        iExists r,after. iFrame. iPureIntro. split; last done.
        by exists (Returned (Some x)),mid.
      + iAssert (satisfies (K.run m miss) (space miss) (interpret svc miss)) as "Hr";
          first by apply Hmiss.
        iApply (run_wand with "(Hr [] Hw Hb Hps)"); first by iPureIntro; lia.
        iIntros (answer) "[Hb H]". iFrame "Hb".
        iDestruct "H" as (r after [Hstep Hstatus]) "[Hw Hps]".
        iExists r,after. iFrame. iPureIntro. split; last done.
        by exists (Returned None),mid.
      + iFrame "Hb". iExists (rejected e),mid. iFrame. iPureIntro. split; last done.
        by exists (Raised e),mid.
  Qed.

  Corollary run_compiled p names args count w ps old :
    Forall eligible args -> length names <= length ps ->
    supports -∗ runtime w None -∗ slots ps old -∗
    run (interpret svc (compile p names args count)) ps
      (post (K.run m (compile p names args count)) w ps old).
  Proof.
    iIntros (Hall Hlen) "#Hsvc Hw Hps".
    iPoseProof (interpret_correct _ (compile_inputs _ p names args count Hall)
      with "Hsvc") as "H".
    iSpecialize ("H" $! w [] [] ps old).
    iApply (run_wand with "(H [] Hw [] Hps)"); last first.
    - by iIntros (answer) "[_ $]".
    - by rewrite /cells /=.
    - iPureIntro. exact (Nat.le_trans _ _ _ (enough _ _ _ _) Hlen).
  Qed.
End Services.
