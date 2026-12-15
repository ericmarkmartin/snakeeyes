From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import DictWalk GraphKeywords.
From SnakeEyes.Iris Require Import Contract Realization DictWalk CursorEntry BoundedLoop.

(* A logical version of the general-key loop. Each test consumes a live
   borrow in the same world. No ownership transfer or method call occurs. *)
Section Scan.
  Context {Σ : gFunctors} {H O : Type}.
  Local Notation args := (H * Z)%type.
  Variable select : binding Σ args (option (Z * (O * O))).
  Variable test : binding Σ O bool.

  Definition step : binding Σ args (args + bool).
  Proof.
    refine {| run := λ a Φ, run select a (λ r, match r with
      | None => Φ (inr true)
      | Some (j,(key,_)) => run test key
          (λ ok, Φ (if ok then inl (a.1,j) else inr false))
      end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand select with "H").
    iIntros ([[j [k v]]|]) "H"; last by iApply "Hk".
    iApply (run_wand test with "H"). iIntros (ok) "H". by iApply "Hk".
  Defined.

  Definition stop : binding Σ args bool.
  Proof.
    refine {| run := λ _ Φ, Φ false |}. iIntros (a Φ Ψ) "H Hk". by iApply "Hk".
  Defined.
  Definition scan := unroll step stop.

  Lemma realize_scan fuel : realizable select -> realizable test -> realizable (scan fuel).
  Proof.
    intros Hselect Htest. apply realize_unroll.
    - iIntros (a Φ) "H". iMod (Hselect a _ with "H") as ([[j [k v]]|]) "H";
        last by iExists (inr true).
      iMod (Htest k _ with "H") as (ok) "H". by iExists _.
    - iIntros (a Φ) "H". by iExists false.
  Qed.

  Context {W E : Type}.
  Variable model : walk_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variables (x : O) (w : W) (err : option E) (xs : cells O).
  Hypothesis physical : positions model w x = Some xs.

  Definition classifier :=
    (□ ∀ key world pending, ⌜live world key⌝ -∗ runtime world pending -∗
        run test key (λ ok, ⌜ok = is_string model world key⌝ ∗ runtime world pending))%I.
  Definition before (a : args) (_ : unit) : iProp Σ :=
    (⌜(0 <= a.2)%Z⌝ ∗ receiver a.1 x ∗ runtime w err)%I.
  Definition suffix (a : args) := remaining xs a.2.
  Definition rank a (_ : unit) := length (suffix a).
  Definition after (a : args) (_ : unit) (ok : bool) : iProp Σ :=
    (⌜ok = keys_match model w (suffix a)⌝ ∗ receiver a.1 x ∗ runtime w err)%I.

  Lemma step_correct :
    select_spec select model runtime receiver live -∗ classifier -∗
    step_rule step before after (decreases rank).
  Proof.
    iIntros "#Hselect #Htest !>" ([p i] []) "(%Hi & Hp & Hw)".
    iPoseProof ("Hselect" $! p x w err xs i with "[//] Hp Hw") as "H".
    iApply (run_wand select with "H"). iIntros (r) "(-> & Hp & Hw & %Hlive)".
    change (0 <= i)%Z in Hi. have Hstep := next_progress xs i Hi.
    destruct (dict_next xs i) as [[j [k v]]|].
    - destruct Hstep as [[Hj _] Htail]. destruct Hlive as [Hk _].
      iApply (run_wand test with "(Htest [//] Hw)"). iIntros (ok) "[-> Hw]".
      destruct (is_string model w k) eqn:Htest.
      + iExists tt. iSplit.
        { iPureIntro. rewrite /decreases /rank /suffix /= Htail /=. lia. }
        iSplitL "Hp Hw".
        { rewrite /before /=. iFrame. iPureIntro. lia. }
        iIntros (ok) "(%Hr & Hp & Hw)". rewrite /after. iFrame.
        iPureIntro. by rewrite /suffix /= Htail /keys_match /= Htest.
      + rewrite /after. iFrame. iPureIntro. by rewrite /suffix /= Htail /keys_match /= Htest.
    - rewrite /after. iFrame. iPureIntro. by rewrite /suffix /= Hstep.
  Qed.

  Lemma scan_correct fuel p :
    (length xs < fuel)%nat ->
    select_spec select model runtime receiver live -∗ classifier -∗
    receiver p x -∗ runtime w err -∗
    run (scan fuel) (p,0%Z) (λ ok,
      ⌜ok = keys_match model w (live_entries xs)⌝ ∗ receiver p x ∗ runtime w err)%I.
  Proof.
    iIntros (Hfuel) "#Hselect #Htest Hp Hw".
    iPoseProof (step_correct with "Hselect Htest") as "#Hstep".
    iPoseProof (bounded_loop step before after stop rank fuel with "Hstep") as "#H".
    iApply ("H" $! (p,0%Z) tt with "[] [Hp Hw]").
    - iPureIntro. change (length (live_entries xs) < fuel)%nat. have := live_length xs. lia.
    - rewrite /before /=. by iFrame.
  Qed.
End Scan.
