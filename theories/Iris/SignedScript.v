From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Length Indexed IndexDispatch
  SequenceStorage GraphTuple HintExample GraphCollection GraphCollectionAPI GraphIndex
  GraphList GraphSlot GraphSigned SignedScript.
From SnakeEyes.Iris Require Import Contract Argument Effects Ownership SequenceStorage
  GraphHandles GraphIndicator GraphRoots CountedGraph GraphReplies GraphCollection GraphList
  StorageRead Loan Realization RealizeEffects Methods ItemCalls IndexDispatch
  RealizeIndex GraphMeasure GraphListRelease GraphSlot GraphRoutes GraphSigned
  GraphListEdit.

Section Services.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable reserve : index_reserve cfg.
  Variable m : Z.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation base := (SignedScript.callbacks cfg reserve m).
  Local Notation state := (queue_state Id).
  Local Notation table := (storage cfg).
  Local Notation hold := (root γ).
  Local Notation store := (managed cfg γ η δ ζ).
  Local Notation active := (GraphList.runtime cfg γ η δ ζ).
  Local Notation count := (api_result (length_value m) Id).
  Local Notation fault := (refuse cfg γ δ TypeFault).
  Local Notation args := (Id * option Id)%type.

  (* The subclass owns the row through the runtime. A borrowed
     receiver suffices to run its mutating length callback. *)
  Definition flip : binding Σ Id count.
  Proof.
    refine {| run := λ x Φ, (∃ w rs h xs, ⌜row w x h xs⌝ ∗ store w rs None ∗
      (store (edit w x h (rev xs)) rs None -∗
         run (scalar γ δ) (measured cfg m xs) Φ))%I |}.
    iIntros (x Φ Ψ) "H Hk". iDestruct "H" as (w rs h xs Hrow) "[Hw H]".
    iExists w,rs,h,xs. iFrame. iSplit; first done.
    iIntros "Hw". by iApply (run_wand with "(H Hw) Hk").
  Defined.

  Lemma realize_flip : realizable flip.
  Proof.
    iIntros (x Φ) "H". iDestruct "H" as (w rs h xs Hrow) "[Hw H]".
    iMod (reverse cfg γ η δ ζ w rs x h xs Hrow with "Hw") as "Hw".
    by iApply (realize_scalar γ δ _ _ with "(H Hw)").
  Qed.

  Lemma flip_contract : ⊢ adjust_length_spec base active hold id flip.
  Proof.
    iIntros "!>" (x w Hlen) "Hx Hw".
    cbn [id SignedScript.callbacks has_seq_length] in Hlen.
    rewrite /SignedScript.available in Hlen.
    destruct (target w x) as [[h xs]|] eqn:Ht; last discriminate.
    iDestruct "Hw" as (rs) "Hw".
    iExists w,rs,h,xs. iFrame "Hw". iSplit; first by iPureIntro; apply target_exact.
    iIntros "Hw". iDestruct (sound with "Hw") as %(Hsafe & _).
    have Hlive : forall e, measured cfg m xs = Raised e -> live (heap (edit w x h (rev xs))) e.
    { intros e. rewrite /measured. destruct (checked_count m xs); first discriminate.
      intros [= <-]. by apply (fault_live _ _ Hsafe). }
    iPoseProof (run_scalar cfg γ η δ ζ (edit w x h (rev xs)) rs
      (measured cfg m xs) Hlive with "Hw") as "H".
    iApply (run_wand (scalar γ δ) with "H"). iIntros (out) "[-> Hw]".
    iExists (edit w x h (rev xs)). iFrame "Hx". iSplit; last by iExists rs.
    iPureIntro. cbn [id SignedScript.callbacks seq_length]. by rewrite Ht.
  Qed.

  (* The fallback method checks that its receiver has list storage.
     Ambient non-sequences and unsupported tuple subclasses are rejected. *)
  Section Delegate.
    Context {X A : Type}.
    Variable loan : X -> iProp Σ.
    Variable owns : A -> iProp Σ.
    Variable obj : X -> Id.
    Local Notation entry := (binding Σ (X * Z) (api_result A Id)).
    Local Notation inspect := (λ (a : X) (_ : Z) w, target w (obj a)).

    Definition forward (call : entry) :=
      select active inspect (λ observed, match observed with Some _ => call | None => fault end).

    Lemma realize_forward call : realizable call -> realizable (forward call).
    Proof.
      intros Hcall. refine (realize_select active inspect
        (λ observed, match observed with Some _ => call | None => fault end) _).
      intros [row|]; first done. exact (realize_refuse cfg γ δ TypeFault).
    Qed.

    Variable invoke : X -> Z -> effect state A Id.

    Lemma forward_contract call :
      (forall a i w, target w (obj a) = None ->
         invoke a i w (Raised (report cfg TypeFault)) w) ->
      (□ ∀ a i w h xs, ⌜row w (obj a) h xs⌝ -∗ loan a -∗ active w None -∗
        run_effect active call (a,i) (invoke a i) w
          (λ out _, loan a ∗ success_refs owns out)) -∗
      foreign cfg γ η δ ζ loan owns obj invoke (forward call).
    Proof.
      iIntros (Hnone) "#Hcall". iIntros "!>" (a i w _) "Ha _ Hw".
      iExists w,None,(target w (obj a)). iFrame "Hw". iSplit; first done. iIntros "Hw".
      destruct (target w (obj a)) as [[h xs]|] eqn:Ht.
      - apply target_exact in Ht.
        iPoseProof ("Hcall" $! a i w h xs with "[//] Ha Hw") as "H".
        iApply (run_effect_wand active call with "H").
        iIntros (out after _) "[Ha Hr]". by iFrame.
      - iDestruct "Hw" as (rs) "Hw".
        iPoseProof (run_refuse cfg γ η δ ζ (A:=A) w rs (a,i) TypeFault with "Hw") as "H".
        iApply (run_wand fault with "H"). iIntros (out) "[-> Hw]". iExists w.
        iSplit; first by iPureIntro; apply Hnone. iSplitL "Ha"; first by iFrame.
        by iExists rs.
    Qed.

    Lemma missing_spec op :
      ⊢ fallback_fail cfg m base γ η δ ζ loan owns obj op fault.
    Proof.
      iIntros "!>" (a i w _) "Ha _ Hw". iDestruct "Hw" as (rs) "Hw".
      iPoseProof (run_refuse cfg γ η δ ζ (A:=A) w rs (a,i) TypeFault with "Hw") as "H".
      iApply (run_wand fault with "H"). iIntros (out) "[-> Hw]". iExists w.
      iSplit; first by iPureIntro; exists (report cfg TypeFault).
      iSplitL "Ha"; first by iFrame. by iExists rs.
    Qed.
  End Delegate.

  Variable drop : binding Σ Id unit.
  Local Notation read := (fetch cfg reserve γ η δ ζ ListPayload).
  Local Notation write := (change cfg reserve γ η δ ζ drop).

  Definition services : GraphSigned.callbacks Σ Id m := {|
    call_length := flip;
    call_read := forward id read;
    call_write := forward fst write;
    missing_read := fault;
    missing_write := fault
  |}.

  Lemma reads_terminate : GraphSigned.reads_terminate m services.
  Proof.
    split; first exact realize_flip. split.
    - exact (realize_forward id read (realize_fetch cfg reserve γ η δ ζ ListPayload)).
    - exact (realize_refuse cfg γ δ TypeFault).
  Qed.

  Lemma writes_terminate : realizable drop -> GraphSigned.writes_terminate m services.
  Proof.
    intros Hdrop. split; first exact realize_flip. split.
    - exact (realize_forward fst write (realize_change cfg reserve γ η δ ζ drop Hdrop)).
    - exact (realize_refuse cfg γ δ TypeFault).
  Qed.

  Lemma reads :
    ⊢ GraphSigned.read_spec cfg m base γ η δ ζ services.
  Proof.
    iSplit; first iApply flip_contract.
    iSplit; last by iApply (missing_spec hold hold id (λ _, Fetch)).
    iApply (forward_contract hold hold id (read_item base) read).
    { intros x i w Ht. cbn [SignedScript.callbacks read_item]. by rewrite /id in Ht; rewrite Ht. }
    iIntros "!>" (x i w h xs Hrow) "Hx Hw". iDestruct "Hw" as (rs) "Hw".
    have Htarget := proj2 (target_exact _ _ _ _) Hrow.
    have Hxs := public_contents (operations cfg) _ _ _ _ _ Hrow.
    iPoseProof (run_fetch cfg reserve γ η δ ζ ListPayload w rs x xs i Hxs with "Hw") as "H".
    iApply (run_wand read with "H"). iIntros (out) "(%Hstep & Hw & Hr)". iExists w.
    iSplit; last first.
    { iSplitL "Hx Hr"; first by iFrame. by iExists _. }
    iPureIntro. cbn [SignedScript.callbacks read_item]. by rewrite /id in Htarget; rewrite Htarget.
  Qed.

  Variable R : gmultiset Id -> Id -> state -> state -> Prop.

  Lemma writes :
    drops cfg γ η δ ζ R drop -∗ GraphSigned.write_spec cfg m base γ η δ ζ services.
  Proof.
    iIntros "#Hdrop". iSplit; first iApply flip_contract.
    iSplit; last by iApply (missing_spec (writing hold) no_loan fst
      (λ a : args, writing_slot a.2)).
    iApply (forward_contract (writing hold) no_loan fst (λ a, write_item base a.2 a.1) write).
    { intros [x v] i w Ht. cbn [SignedScript.callbacks write_item fst snd]. by rewrite Ht. }
    iIntros "!>" ([x v] i w h xs Hrow) "[Hx Hv] Hw". iDestruct "Hw" as (rs) "Hw".
    have Htarget := proj2 (target_exact _ _ _ _) Hrow.
    iPoseProof (run_change cfg reserve γ η δ ζ drop R w rs x h xs i v Hrow
      with "Hdrop Hv Hw") as "H".
    iApply (run_wand write with "H"). iIntros (out) "H".
    iDestruct "H" as (after [Hstep _]) "[Hv Hw]". iExists after.
    iSplit; last first.
    { iSplitL "Hx Hv"; last by iExists rs. destruct out; by iFrame. }
    iPureIntro. cbn [SignedScript.callbacks write_item fst snd]. by rewrite Htarget.
  Qed.
End Services.
