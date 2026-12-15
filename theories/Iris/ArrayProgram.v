From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectProgram ArrayDrain ArrayProgram.
From SnakeEyes.Iris Require Import Contract Effects Methods Ownership OperatorPhase
  GraphTransition Realization RootExchange BoundedLoop ArrayDrain.

Section Program.
  Context `{Countable Id, !objectsG Σ Id} {W M N C A : Type}
    `{!ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Variable kept : W -> list Id.
  Variable p : array_program W Id M N C A Id.
  Variable partial : C -> list Id.
  Variable result : A -> list Id.
  Local Notation hold := (root γ).
  Local Notation runtime := (account γ pool η kept).
  Local Notation owned xs := (roots γ xs).
  Local Notation cursor := (λ c, owned (partial c)).
  Local Notation reply := (λ v, owned (result v)).
  Local Notation out := (api_result A Id).
  Local Notation config := (Id * M * C)%type.
  Local Notation m := (ArrayProgram.model p).
  Local Notation invoke := (RootExchange.call γ pool η kept).
  Local Notation apply_call := (RootExchange.run_call γ pool η kept).

  Definition item_ids (x : option Id) := match x with Some y => [y] | None => [] end.
  Definition put_ids (arg : C * Id) := arg.2 :: partial arg.1.
  Definition read_action (arg : Id * M) := advance p arg.1 arg.2.
  Definition store_action (arg : C * Id) := transfer p arg.1 arg.2.

  Definition reserve := invoke (allocate p) (λ _, []) partial.
  Definition next := invoke read_action (λ _, []) item_ids.
  Definition append := invoke store_action put_ids partial.
  Definition seal := invoke (complete p) partial result.
  Definition discard := exchange γ pool η kept
    (λ c w err, (tt, match err with Some e => abort p c e w | None => w end, err))
    partial (λ _, []).

  Variable admitted : Id -> M -> N -> W -> Prop.
  Variable carried : iProp Σ.

  Lemma reserve_ok : ⊢ allocate_spec m runtime admitted carried cursor reserve.
  Proof.
    iIntros "!>" (it token n w _) "HP Hw".
    iApply (run_effect_frame with "HP").
    iApply (apply_call (allocate p) (λ _, []) partial n w with "Hw []").
    rewrite RootExchange.none. done.
  Qed.

  Lemma next_ok : ⊢ read_spec m runtime hold admitted next.
  Proof.
    iIntros "!>" (it token c w _) "Hit Hw". iApply (run_effect_frame with "Hit").
    iPoseProof (apply_call read_action (λ _, []) item_ids (it,token) w with "Hw []") as "H".
    { rewrite RootExchange.none. done. }
    iApply (run_effect_wand with "H"). iIntros ([[x|]|e] last _) "Hx".
    - by rewrite /= /item_ids RootExchange.one.
    - done.
    - done.
  Qed.

  Lemma append_ok : ⊢ append_spec m runtime hold admitted carried cursor append.
  Proof.
    iIntros "!>" (it token c w x mid _ _) "HP Hc Hx Hw".
    iApply (run_effect_frame with "HP").
    iApply (apply_call store_action put_ids partial (c,x) mid with "Hw [Hc Hx]").
    rewrite /put_ids /= RootExchange.more. by iFrame.
  Qed.

  Lemma seal_ok : ⊢ finish_spec m runtime admitted carried cursor reply seal.
  Proof.
    iIntros "!>" (it token c w mid _ _) "HP Hc Hw".
    iApply (run_effect_frame with "HP").
    iApply (apply_call (complete p) partial result c mid with "Hw Hc").
  Qed.

  Lemma discard_ok : ⊢ cancel_spec m runtime admitted carried cursor discard.
  Proof.
    iIntros "!>" (it token c w e mid _ _) "HP Hc Hw".
    iExists mid,(Some e). iFrame. iIntros "Hw _".
    iExists (abort p c e mid). by iFrame.
  Qed.

  (* The fallback is unreachable for admitted calls. Choosing a
     concrete value keeps the binding realizable on arbitrary inputs. *)
  Variable fallback : out.
  Definition otherwise : binding Σ config out.
  Proof.
    refine {| run := λ _ Φ, Φ fallback |}. iIntros (arg Φ Ψ) "H Hk". by iApply "Hk".
  Defined.
  Definition worker limit :=
    entry reserve (unroll (ArrayDrain.step next append seal discard) otherwise limit).

  Lemma realize limit : (∀ x, live pool x) -> realizable (worker limit).
  Proof.
    intros Hlive. refine (realize_bounded reserve next append seal discard otherwise limit
      _ _ _ _ _ _).
    - apply realize_call. exact Hlive.
    - apply realize_call. exact Hlive.
    - apply realize_call. exact Hlive.
    - apply realize_call. exact Hlive.
    - apply realize_exchange. exact Hlive.
    - iIntros (arg Φ) "H". by iExists fallback.
  Qed.

  Variable rank : config -> W -> nat.
  Variable limit : nat.
  Hypothesis Hadvance : advancing m admitted (decreases rank).
  Hypothesis Hbelow : below m admitted rank limit.

  Lemma worker_ok : ⊢ builder_spec m runtime hold admitted carried reply (worker limit).
  Proof.
    iApply (bounded_worker m runtime hold admitted carried cursor reply reserve next
      append seal discard otherwise rank limit Hadvance Hbelow with "[] [] [] [] []").
    - iApply reserve_ok.
    - iApply next_ok.
    - iApply append_ok.
    - iApply seal_ok.
    - iApply discard_ok.
  Qed.

  Lemma execute it token n w fuel r last :
    (∀ x, live pool x) -> admitted it token n w ->
    ArrayProgram.execute p it token fuel n w = Some (r,last) ->
    carried -∗ hold it -∗ runtime w None ==∗
      carried ∗ hold it ∗ success_refs reply r ∗ runtime last (pending r).
  Proof.
    iIntros (Hlive Hvalid Hrun) "HP Hit Hw".
    iPoseProof worker_ok as "#Hworker".
    iPoseProof ("Hworker" $! it token n w with "[//] HP Hit Hw") as "H".
    iMod (realize limit Hlive (it,token,n) _ with "H") as (out) "H".
    iDestruct "H" as (final Hstep) "((HP & Hit & Hr) & Hw)".
    apply (execute_ok p it token fuel n w _ _ Hrun) in Hstep as [-> ->]. by iFrame.
  Qed.
End Program.
