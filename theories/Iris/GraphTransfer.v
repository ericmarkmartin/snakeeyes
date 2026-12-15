From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectLoop Objects SequenceStorage DictStorage SetStorage
  DictTransfer GraphTransfer.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles GraphIndicator GraphRoots
  Realization RealizeEffects SequenceStorage DictStorage SetStorage SetState.
From SnakeEyes.Iris Require Import Effects Keyed EffectLoop BoundedEffect DictTransfer.

Section Transfer.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id)}.
  Variable γ : object_names.
  Variable η κ ζ : gname.
  Local Notation state := (set_world Id).
  Local Notation hold := (root γ).
  Local Notation pair := (Id * Id)%type.
  Local Notation pinned := (graph_pin γ).
  Context {Hash : Type}.
  Variable saved : state -> Id -> Z -> Id -> Hash.
  Local Notation source := (view saved).
  Local Notation item := (option (Z * Id * Hash))%type.
  Local Notation result := (api_result unit Id).
  Local Notation inputs := (λ a : pair, hold a.1 ∗ hold a.2)%I.
  Local Notation read := (read_set γ η κ ζ).

  Definition select w (a : Id * Z) := next source w a.1 a.2.
  Definition size w (a : pair) := (0%Z,allowance source w a.2).

  Definition read_key : binding Σ (Id * Z) item.
  Proof.
    refine {| run := λ a Φ, run (read select) a (λ out, match out with
    | Some (_,key,_) => run pinned (Some key) (λ _, Φ out)
    | None => Φ None
    end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand (read select) with "H").
    iIntros ([[[j key] h]|]) "H"; last by iApply "Hk".
    iApply (run_wand pinned with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Variable put : binding Σ (Id * Id * Hash) result.
  Definition walk := counted (read size) (entry read_key put) (pure_binding (λ _, tt)).

  Lemma realize_key : realizable read_key.
  Proof.
    iIntros (a Φ) "H".
    iMod (realize_read_set γ η κ ζ select a _ with "H") as ([[[j key] h]|]) "H".
    - iMod (realize_pin γ (Some key) _ with "H") as (_) "H". by iExists (Some (j,key,h)).
    - by iExists None.
  Qed.

  Lemma realize_walk : realizable put -> realizable walk.
  Proof.
    intros Hput. apply realize_bounded; [apply realize_key|done|apply realize_read_set|apply realize_pure].
  Qed.

  Context `{!ghost_varG Σ (option Id)}.
  Variable δ : gname.
  Variables target exc : Id.
  Local Notation runtime := (set_runtime γ η κ ζ δ target exc).
  Local Notation project := (read_current γ η κ ζ δ target exc).
  Variable insert : Id -> Id -> Hash -> effect state unit Id.
  Variable admitted : state -> Id -> Id -> Prop.

  Lemma begin_correct :
    ⊢ budget runtime inputs (valid admitted) initial (DictTransfer.budget source) (read size).
  Proof.
    iIntros "!>" ([x src] w _) "Hargs Hw".
    iApply (project size (x,src) w None with "Hw").
    iIntros "Hw". iFrame. iPureIntro. split; first done.
    rewrite /size /DictTransfer.budget /allowance /=. lia.
  Qed.

  Lemma read_correct :
    ⊢ read_spec source insert runtime hold admitted read_key.
  Proof.
    iIntros "!>" (x src pos w Hactive) "Hsrc Hw".
    iApply (project select (src,pos) w None with "Hw").
    iIntros "Hw". rewrite /select /=.
    destruct (next source w src pos) as [[[j key] h]|] eqn:Hnext; last by iFrame.
    iAssert ⌜live (SetState.heap w) key⌝%I as %Hlive.
    { rewrite state_storage.
      iDestruct "Hw" as (rs hdr p) "((([_ [Hs _]] & _ & %Hd) & _) & _)".
      iDestruct (store_closed with "Hs") as %Hclosed.
      iPureIntro. exact (key_live saved w src pos j key h Hclosed Hd Hnext). }
    iDestruct "Hw" as "[Hg Hrest]". iDestruct "Hg" as (rs) "[Hs He]".
    iExists (SetState.heap w),rs. iFrame "Hs". iSplit; first done.
    iIntros "Hs Hkey".
    iFrame "Hsrc Hkey". iSplit; first done. iFrame "Hrest". iExists _. by iFrame.
  Qed.

  Lemma walk_correct allowed :
    admissible source insert admitted allowed -> nonexpanding source insert admitted ->
    insert_spec insert runtime hold allowed put -∗
    transfer_spec source insert runtime hold admitted walk.
  Proof.
    iIntros (Hsafe Hbound) "#Hput".
    iApply (bounded _ _ _ _ _ _ _ _ _ _ Hsafe Hbound with "[] [] Hput").
    - iApply begin_correct.
    - iApply read_correct.
  Qed.

  (* In a larger runtime the active cursor can expose the destination
     storage. The closing continuation restores the rest of the world
     after each read. Insertions receive the whole runtime, including
     any permission to mutate the source. *)
  Variable whole : state -> option Id -> iProp Σ.
  Local Notation current := (active source insert admitted).

  Definition expose : iProp Σ :=
    (□ ∀ x src pos w, ⌜current (x,src) pos w⌝ -∗ whole w None -∗
      runtime w None ∗ (runtime w None -∗ whole w None))%I.

  Lemma walk_framed allowed :
    admissible source insert admitted allowed -> nonexpanding source insert admitted ->
    expose -∗ insert_spec insert whole hold allowed put -∗
    transfer_spec source insert whole hold admitted walk.
  Proof.
    iIntros (Hsafe Hbound) "#Hopen #Hput".
    iApply (bounded _ _ _ _ _ _ _ _ _ _ Hsafe Hbound with "[] [] Hput").
    - iIntros "!>" ([x src] w Hvalid) "Hargs Hw".
      have Hfirst : current (x,src) 0%Z w :=
        Beginning (step source insert (x,src)) (initial (x,src)) (valid admitted (x,src)) w Hvalid.
      iDestruct ("Hopen" $! x src 0%Z w with "[//] Hw") as "[Hw Hclose]".
      iPoseProof begin_correct as "#Hbegin".
      iApply (run_wand (read size) with "(Hbegin [//] Hargs Hw)").
      iIntros (out) "(%Hn & Hargs & Hw)". iFrame. iSplit; first done. by iApply "Hclose".
    - iIntros "!>" (x src pos w Hactive) "Hsrc Hw".
      iDestruct ("Hopen" $! x src pos w with "[//] Hw") as "[Hw Hclose]".
      iPoseProof read_correct as "#Hread".
      iApply (run_wand read_key with "(Hread [//] Hsrc Hw)").
      iIntros (out) "(%Hnext & Hkey & Hsrc & Hw)". iFrame.
      iSplit; first done. by iApply "Hclose".
  Qed.
End Transfer.
