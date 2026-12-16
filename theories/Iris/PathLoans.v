From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects TupleView GraphArguments Result Effects
  ParseUnits PathConversion PathGraph PathCodec PathTuple PathSchedule.
From SnakeEyes.Iris Require Import Contract Realization Ownership BindingScope GraphBootstrap
  GraphEdit EditIndicator GraphPins TupleLoans ConverterVisits ParseUnits ParseConverters
  PathSlot PathCell PathCases PathScenario PathTuple PathSchedule.

Lemma reachable w t :
  live (heap w) t -> Forall (live (heap w)) (children t).
Proof.
  intros _. rewrite /children -(tuple_view w).
  destruct (read_tuple (heap w) t) as [xs|] eqn:H; last by constructor.
  exact (tuple_live _ _ _ (closed w) H).
Qed.


Section Destinations.
  Context {Σ : gFunctors} {W O E H C L S : Type}.
  Variable paths : path_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receive : H -> O -> iProp Σ.
  Variable extra : O -> iProp Σ.
  Variable absent : H.
  Variable saved : L -> S -> iProp Σ.
  Variable strong : L -> O -> iProp Σ.
  Variable cleared : L -> iProp Σ.
  Variable call : C -> binding Σ (H * L) PathConversion.response.
  Local Notation slot := (λ input, path_slot paths runtime input absent saved strong cleared call).

  Lemma adapt_paths :
    ⊢ adapt (slot receive) (slot (λ h t, (receive h t ∗ extra t)%I)).
  Proof.
    iIntros "!>" (a d) "[#Hapi Hd]". iSplitL "Hd".
    - iSplitL ""; first by iApply with_resources. done.
    - iIntros (state') "[_ Hd]". by iSplitL "".
  Qed.
End Destinations.

Section Public.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat), !ghost_varG Σ (option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation state := (edit_state γ heap η).
  Local Notation hold := (root γ).
  Local Notation raw := (argument hold).
  Local Notation callback := (PathCases.convert γ η).

  Definition destination := path_slot model state raw None cell (own hold pointer) cleared callback.
  Definition parser := scoped (invoke γ η).

  Lemma pins : ⊢ supply state raw (receive γ).
  Proof.
    iApply (supply_pins γ heap η raw children reachable). by iIntros (h x) "[_ $]".
  Qed.

  Lemma destinations : ⊢ adapt destination (slot γ η).
  Proof. iApply adapt_paths. Qed.

  (* The caller only lends the original receiver. All item loans
     are private, including when the same object occurs twice. *)
  Theorem parser_ok count :
    ⊢ paths_spec args model state raw None cell (own hold pointer) cleared callback
      name count parser.
  Proof.
    iApply (expose state raw (receive γ) destination (slot γ η) name
      (parse units) (λ _ _, profile units count) (invoke γ η)).
    - iApply pins.
    - iApply destinations.
    - iApply paths_ok.
  Qed.

  Lemma parser_available : realizable parser.
  Proof. by apply realize_scoped, PathTuple.available. Qed.

  Definition reply s k p q r a b c :=
    (hold (input s) ∗ slots destination directions (calls p q r a b c) (outputs (result s k)) ∗
      state (final s k) (pending (outcome (result s k))))%I.

  Theorem run_public s k p q r a b c :
    hold (input s) -∗ cell p a -∗ cell q b -∗ cell r c -∗ state (start k) None -∗
    run parser (Some (input s), format s, calls p q r a b c)
      (λ out, ⌜out = result s k⌝ ∗ reply s k p q r a b c).
  Proof.
    iIntros "Hi Hp Hq Hr Hw".
    iPoseProof (run_triple state raw None cell (own hold pointer)
      cleared callback name parser (Some (input s)) (format s)
      BytesPath TextPath p q r a b c s k with "[] [Hi] [] [] [] Hp Hq Hr Hw") as "H".
    { iApply parser_ok. }
    { iFrame. by iPureIntro. }
    { iPureIntro. reflexivity. }
    { iApply convert_ok. }
    { iApply convert_ok. }
    iApply (run_wand with "H"). iIntros (out) "($ & [_ Hi] & _ & Hs & Hw)".
    rewrite /reply. by iFrame.
  Qed.
End Public.

Section Fresh.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat), !ghost_varG Σ (option nat)}.

  (* Import only one root, even in the two-argument alias case.
     In particular, a caller does not owe loans for the children. *)
  Theorem realize_public s k a b c :
    ⊢ |==> ∃ γ η p q r, reply γ η s k p q r a b c.
  Proof.
    iMod (bootstrap_graph (heap (start k)) {[+ input s +]} (closed _))
      as (γ) "(Hs & _ & Ht)".
    { intros t H. apply gmultiset_elem_of_singleton in H as ->.
      apply constant_live, list_elem_of_In. destruct s; vm_compute;
        repeat first [left; reflexivity | right]. }
    iEval (rewrite big_sepMS_singleton) in "Ht".
    iMod (ghost_var_alloc (start k,@None nat)) as (η) "Hv".
    iMod (ghost_var_alloc a) as (p) "Hp".
    iMod (ghost_var_alloc b) as (q) "Hq".
    iMod (ghost_var_alloc c) as (r) "Hr".
    iPoseProof (run_public γ η s k p q r a b c with "Ht Hp Hq Hr [Hs Hv]") as "H".
    { iExists _. by iFrame. }
    iMod (parser_available γ η _ _ with "H") as (out) "[_ H]". by iExists γ,η,p,q,r.
  Qed.

  (* The failed parse has already ended, so its private loans cannot
     supply the retry. Open a fresh loan from the returned tuple and
     keep the original exception alive while fetching the new result. *)
  Theorem retry c :
    ⊢ |==> ∃ γ η p q r, root γ triple_args ∗
      cleared p ∗ cleared q ∗ cell r c ∗ root γ value_error ∗ root γ new_text ∗
      edit_state γ heap η (Runtime.PathCases.next (final Rollback StringResult)) None.
  Proof.
    iMod (realize_public Rollback StringResult None None c)
      as (γ η p q r) "(Ht & Hslots & Hw)".
    iDestruct "Hslots" as "([_ Hp] & [_ Hq] & [_ Hr] & _)".
    iPoseProof (take_ok γ heap η) as "#Htake".
    iPoseProof ("Htake" $! (final Rollback StringResult) (Some value_error) with "Hw") as "H".
    iMod (realize_take γ heap η _ _ with "H") as (v) "[[_ He] Hw]".
    iPoseProof (pins γ η) as "#Hopen".
    iMod ("Hopen" $! (Some triple_args) triple_args (final Rollback StringResult)
      with "[Ht] Hw") as "([Ht [Hx Htail]] & Hw & Hclose)".
    { iFrame. by iPureIntro. }
    iPoseProof (run_next γ η (final Rollback StringResult) (proj2 mutation_survives)
      with "Hx Hw") as "H".
    iMod (resolve_available γ η _ _ with "H") as (out) "(_ & Hx & Hy & Hw)".
    iMod ("Hclose" with "[Ht Hx Htail] Hw") as "[[_ Ht] Hw]"; first by iFrame.
    iModIntro. iExists γ,η,p,q,r. by iFrame.
  Qed.
End Fresh.
