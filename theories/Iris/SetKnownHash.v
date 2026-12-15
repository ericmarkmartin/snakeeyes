From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectLoop DictTransfer.
From SnakeEyes.Iris Require Import Contract Effects Keyed Publication Loop EffectLoop
  BoundedLoop Realization BoundedEffect.
From SnakeEyes.Runtime Require Import Number Mutation HashProbe SetInsertion SetAdd.
From SnakeEyes.Iris Require Import SetInsertion SetAdd DictTransfer.

(* Entry to set_add_entry with a pinned key and a supplied hash.
   Neither hashing nor retaining the candidate is repeated here. *)
Section Known.
  Context `{Σ : gFunctors} {W O P E : Type} {maximum : Z} `{EqDecision O}.
  Variable m : probe_protocol W O P E maximum.
  Variable backend : set_backend W O E.
  Variable data : table_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation hash := (hash_value maximum).
  Local Notation valid := (mutable_set data).
  Local Notation args := (O * O * hash)%type.
  Local Notation dest := (api_result (option set_slot) E).
  Local Notation status := (api_result unit E).
  Variable allowed : W -> O -> O -> hash -> Prop.
  Variable find : binding Σ args dest.
  Variable install : binding Σ (args * dest) status.

  Definition known_commit : iProp Σ :=
    (□ ∀ x key h before d w, ⌜allowed before x key h⌝ -∗ ⌜search m x key h before d w⌝ -∗
      hold x -∗ hold key -∗ runtime w (pending d) -∗
      run_effect runtime install (x,key,h,d) (commit m backend x key h d) w (λ _ _, hold x))%I.

  Definition known_add : binding Σ args status.
  Proof.
    refine {| run := λ a Φ, run find a (λ d, run install (a,d) Φ) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand find with "H"). iIntros (d) "H".
    by iApply (run_wand install with "H Hk").
  Defined.

  Definition valid_hash := forall w x key h, allowed w x key h -> valid w x.

  Lemma from_commit :
    valid_hash -> commit_spec m backend data runtime hold install -∗ known_commit.
  Proof.
    iIntros (Hvalid) "#Hcommit !>". iIntros (x key h before d w Hok Hsearch) "Hx Hkey Hw".
    by iApply ("Hcommit" $! x key h before d w with "[] [//] Hx Hkey Hw"); iPureIntro; eapply Hvalid.
  Qed.

  (* Backends restricted to a specific hash can also reuse their
     existing reachable-commit proof if the saved hash is admissible.
     The premise is pure evidence. This binding executes no callback. *)
  Lemma from_reachable :
    valid_hash ->
    (forall w x key h, allowed w x key h ->
      exists start, valid start x /\ compute_hash m key start (Returned h) w) ->
    reachable_commit_spec m backend data runtime hold install -∗ known_commit.
  Proof.
    iIntros (Hvalid Hhash) "#Hcommit !>". iIntros (x key h before d w Hok Hsearch) "Hx Hkey Hw".
    have Hbefore := Hvalid _ _ _ _ Hok.
    destruct (Hhash _ _ _ _ Hok) as (start & Hstart & Hcomputed).
    by iApply ("Hcommit" $! x key h start before d w with "[//] [//] [//] [//] Hx Hkey Hw").
  Qed.

  Definition known_search : iProp Σ :=
    (□ ∀ x key h w, ⌜allowed w x key h⌝ -∗
      hold x -∗ hold key -∗ runtime w None -∗
      run_effect runtime find (x,key,h) (search m x key h) w (λ _ _, hold x ∗ hold key))%I.

  Lemma from_search :
    valid_hash -> search_spec m runtime hold valid find -∗ known_search.
  Proof.
    iIntros (Hvalid) "#Hfind !>". iIntros (x key h w Hok) "Hx Hkey Hw".
    have Hbefore := Hvalid _ _ _ _ Hok.
    by iApply ("Hfind" $! (x,key,h) w with "[//] [Hx Hkey] Hw"); iFrame.
  Qed.

  Lemma implement_known :
    known_search -∗ known_commit -∗
    insert_spec (after_hash m backend) runtime hold allowed known_add.
  Proof.
    iIntros "#Hfind #Hcommit !>" (x key h w Hok) "Hx Hkey Hw".
    iPoseProof ("Hfind" $! x key h w with "[//] Hx Hkey Hw") as "H".
    iApply (run_wand find with "H"). iIntros (d) "H".
    iDestruct "H" as (mid Hsearch) "[[Hx Hkey] Hw]".
    iPoseProof ("Hcommit" $! x key h w d mid with "[//] [//] Hx Hkey Hw") as "H".
    iApply (run_wand install with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hcommit) "[Hx Hw]". iExists after. iFrame.
    iPureIntro. by exists d,mid.
  Qed.

  Lemma realize_known :
    realizable find -> realizable install -> realizable known_add.
  Proof.
    iIntros (Hfind Hinstall a Φ) "H".
    iMod (Hfind a _ with "H") as (d) "H". by iApply (Hinstall (a,d)).
  Qed.
End Known.
