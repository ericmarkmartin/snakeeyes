From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Number SequenceStorage DictStorage
  SetStorage HashProbe SetInsertion SetAdd SetRemoval LinearSet LinearSearch LinearAdd
  DictCollision CollisionFactory.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles GraphIndicator GraphRoots
  Realization RealizeEffects SetStorage SetExchange SetState DictionaryState DictRealization
  Effects DictTransfer SetAdd SetKnownHash RealizeSet LinearAdd CollisionStorage.

Section Insert.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id)}.
  Variable γ : object_names.
  Variable η κ ζ : gname.
  Local Notation state := (set_world Id).
  Local Notation hold := (root γ).
  Local Notation drop := (drop_input γ).
  Local Notation pin := (graph_pin γ).
  Implicit Types (w : state) (x key : Id) (err : option Id) (frozen : bool).
  Context `{!ghost_varG Σ (option Id)}.
  Variable δ : gname.
  Variable p : collision_profile Id.
  Local Notation src := (origin p).
  Local Notation target := (destination p).
  Local Notation first := (resident p).
  Local Notation second := (candidate p).
  Local Notation exc := (memory_error p).
  Local Notation witness := (truth_token p).
  Local Notation installed := (set_runtime γ η κ ζ δ target exc).
  Local Notation here w := (table w target).

  Context {maximum : Z}.
  Variable common : hash_value maximum.
  Variable mode : option bool.
  Local Notation hash := (hash_value maximum).
  Local Notation test := (DictCollision.probes src mode witness common).
  Local Notation runtime := (CollisionStorage.runtime γ η κ ζ δ p).
  Local Notation allowed := (CollisionFactory.allowed p common).
  Local Notation good w := (LinearSet.valid common target w target).
  Local Notation response := (api_result (option set_slot) Id).
  Local Notation clear := (flush γ η κ).
  Local Notation error := (graph_raise γ δ).
  Local Notation result key := (decision mode key).
  Local Notation install := (commit_key γ η κ ζ (maximum := maximum) (Id := Id)).

  (* The first comparison empties the source, preserving both keys.
     The graph models a specialized method with known truth outcome.
     Failing comparisons install the candidate itself in the indicator. *)
  Definition reply : binding Σ Id response.
  Proof.
    refine {| run := λ key Φ, match mode with
    | Some _ => Φ (result key)
    | None => run error (Some key) (λ _, Φ (result key))
    end |}.
    iIntros (key Φ Ψ) "H Hk". destruct mode; first by iApply "Hk".
    iApply (run_wand error with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Definition inspect w x := head (members (table w x)).
  Local Notation read := (read_set γ η κ ζ inspect).
  Definition find : binding Σ (Id * Id * hash) response.
  Proof.
    refine {| run := λ a Φ, run read a.1.1 (λ r, match r with
    | None => Φ (Returned (Some (Unused 0)))
    | Some k => run pin (Some k) (λ _, run clear src (λ _,
        run reply a.1.2 (λ out, run drop k (λ _, Φ out))))
    end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand read with "H").
    iIntros ([k|]) "H"; last by iApply "Hk".
    iApply (run_wand pin with "H"). iIntros (_) "H".
    iApply (run_wand clear with "H"). iIntros (_) "H".
    iApply (run_wand reply with "H"). iIntros (out) "H".
    iApply (run_wand drop with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Lemma realize_reply : realizable reply.
  Proof.
    iIntros (key Φ) "H". iEval (rewrite /reply) in "H". destruct mode as [b|].
    - by iExists (decision (Some b) key).
    - iMod (realize_raise γ δ (Some key) (λ _, Φ (Raised key)) with "H") as (u) "H". by iExists (Raised key).
  Qed.

  Lemma realize_find : realizable find.
  Proof.
    iIntros ([[x key] h] Φ) "H".
    iMod (realize_read_set γ η κ ζ inspect x _ with "H") as ([k|]) "H".
    - iMod (realize_pin γ (Some k) _ with "H") as (_) "H".
      iMod (realize_flush γ η κ src _ with "H") as (_) "H".
      iMod (realize_reply key _ with "H") as (out) "H".
      iMod (realize_drop_input γ k _ with "H") as (_) "H". by iExists out.
    - by iExists (Returned (Some (Unused 0))).
  Qed.

  Lemma run_reply w key Φ :
    hold key -∗ installed w None -∗
    (hold key -∗ installed w (pending (result key)) -∗ Φ (result key)) -∗ run reply key Φ.
  Proof.
    iIntros "Hkey Hw Hk". rewrite /reply. destruct mode as [[|]|]; try by iApply ("Hk" with "Hkey Hw").
    iDestruct (SetState.owned_live with "Hw Hkey") as %Hlive.
    iPoseProof (graph_raise_spec γ δ SetState.heap (SetState.extra γ η κ ζ target exc)
      w None key Hlive with "Hw") as "H".
    iApply (run_wand error with "H"). iIntros (_) "Hw". by iApply ("Hk" with "Hkey Hw").
  Qed.

  Lemma find_correct : ⊢ known_search test runtime hold allowed find.
  Proof.
    iIntros "!>" (x key h w [-> [-> [Hvalid Hcase]]]) "Hx Hkey Hw".
    have Hreg := proj1 (proj2 Hvalid).
    iDestruct (expose γ η κ ζ δ p w None Hreg with "Hw") as "[Hw Hd]".
    iApply (SetState.read_current γ η κ ζ δ target exc inspect target w None with "Hw").
    iIntros "Hw". destruct Hcase as [[-> Hempty]|[-> Hsingle]].
    - rewrite /inspect Hempty. iExists w. iFrame "Hx Hkey".
      iSplit; first by iPureIntro; apply (vacant_at src mode witness common w target first Hempty).
      iApply restore. by iFrame.
    - have Hhead : inspect w target = Some first by rewrite /inspect Hsingle.
      have Hmember : first ∈ members (here w) by rewrite Hsingle; left.
      rewrite Hhead.
      iApply (pin_resident γ η κ ζ δ p w first _ Hmember with "Hw").
      iIntros "Hr Hw". iApply (run_flush γ η κ ζ δ p w with "[Hw Hd]"); first by iFrame.
      iIntros "[Hw Hd]". iApply (run_reply with "Hkey Hw"). iIntros "Hkey Hw".
      iPoseProof (SetState.deferred_drop γ η κ ζ δ target exc) as "#Hdrop".
      iApply (run_wand drop with "(Hdrop Hr Hw)"). iIntros (_) "H".
      iDestruct "H" as (after ->) "Hw". iExists (emptied src w). iFrame "Hx Hkey".
      iSplit.
      + iPureIntro. by apply (collision_at src mode witness common w target first second Hsingle (distinct p)).
      + iApply restore. by iFrame.
  Qed.

  Local Notation operation key d := (commit test backend target key common d).
  Local Notation args key d := (target,key,common,d).
  Local Notation progress key d w :=
    (run_effect runtime install (args key d) (operation key d) w (λ _ _, hold target)).

  Lemma place_key w key slot :
    good w -> choice common w target key common = Some slot ->
    request w target key common slot = None ->
    hold target -∗ hold key -∗ runtime w None -∗
    progress key (Returned (Some slot)) w.
  Proof.
    iIntros (Hvalid Hchoice Hrequest) "Hx Hkey Hw".
    have Hreg := proj1 (proj2 Hvalid).
    iDestruct (expose γ η κ ζ δ p w None Hreg with "Hw") as "[Hw Hd]".
    iApply (run_publish γ η κ ζ δ target exc common w key slot _ Hvalid Hchoice
      with "Hw Hkey"). iIntros "Hw". rewrite Hrequest.
    iExists (staged w target key common slot). iFrame "Hx".
    iSplit.
    - iPureIntro. apply (committed common witness w target key common slot Hreg).
      by rewrite /updated Hrequest.
    - iApply restore. by iFrame.
  Qed.

  Lemma commit_correct :
    ⊢ known_commit test backend runtime hold allowed install.
  Proof.
    iIntros "!>" (x key h w d mid [-> [-> [Hvalid Hcase]]] Hsearch) "Hx Hkey Hw".
    have Hreg := proj1 (proj2 Hvalid). destruct Hcase as [[-> Hempty]|[-> Hsingle]].
    - apply (vacant_at src mode witness common w target first Hempty) in Hsearch as [-> ->].
      destruct (first_slot common w target first Hempty) as [Hchoice Hrequest].
      by iApply (place_key _ _ _ Hvalid Hchoice Hrequest with "Hx Hkey Hw").
    - apply (collision_at src mode witness common w target first second Hsingle (distinct p))
        in Hsearch as [-> ->].
      have Hgood := cleared_valid src common w target Hvalid.
      have Hused := proj1 (proj2 Hgood).
      iDestruct (expose γ η κ ζ δ p _ _ Hused with "Hw") as "[Hw Hd]".
      destruct mode as [[|]|].
      + iPoseProof (SetState.deferred_drop γ η κ ζ δ target exc) as "#Hdrop".
        iApply (run_wand drop with "(Hdrop Hkey Hw)"). iIntros (_) "H".
        iDestruct "H" as (after ->) "Hw". iExists (emptied src w).
        iFrame "Hx". iSplit; first done. iApply restore. by iFrame.
      + have Htable : here (emptied src w) = single common first by rewrite same_table.
        have [Hchoice Hrequest] := second_slot common _ target _ _ Htable (distinct p).
        iApply (place_key _ _ _ Hgood Hchoice Hrequest with "Hx Hkey [Hw Hd]").
        iApply restore. by iFrame.
      + iPoseProof (SetState.deferred_drop γ η κ ζ δ target exc) as "#Hdrop".
        iApply (run_wand drop with "(Hdrop Hkey Hw)"). iIntros (_) "H".
        iDestruct "H" as (after ->) "Hw". iExists (emptied src w).
        iFrame "Hx". iSplit; first done. iApply restore. by iFrame.
  Qed.

  Definition insert := known_add find install.

  Lemma insert_correct :
    ⊢ DictTransfer.insert_spec (after_hash test backend) runtime hold allowed insert.
  Proof.
    iApply (implement_known _ _ _ _ _ _ _ with "[] []").
    - iApply find_correct.
    - iApply commit_correct.
  Qed.

  Lemma realize_insert : realizable insert.
  Proof.
    apply realize_known; first apply realize_find. apply realize_commit.
    - apply realize_reindex, realize_edit.
    - apply realize_edit.
    - apply realize_drop_input.
  Qed.
End Insert.
