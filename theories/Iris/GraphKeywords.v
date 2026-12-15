From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects SequenceStorage
  DictWalk DictStorage GraphCursor GraphKeywords.
From SnakeEyes.Iris Require Import Contract Realization Ownership GraphHandles GraphIndicator
  Loan GraphReplies DictionaryState DictWalk GraphCursor KeywordScan.

Section Keywords.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variable unicode : Id -> bool.
  Variables target invalid internal : Id.
  Local Notation state := (dictionary_world Id).
  Local Notation model := (readings unicode invalid internal).
  Local Notation base := (dictionary_runtime γ η κ δ target invalid).
  Local Notation receive := (graph_handle γ).
  Local Notation live_at := (λ w : state, live (heap w)).
  Local Notation inspect := (read_dictionary γ η κ).
  Local Notation plan := (inspect (@allowance Id _ _)).
  Local Notation query := (inspect (@cursor Id _ _)).
  Local Notation flag := (inspect (string_key unicode)).
  Local Notation loop := (KeywordScan.scan query flag).
  Local Notation answer := (verdict unicode invalid internal).
  Local Notation reply := (graph_reply γ δ (λ _ : unit, @None Id)).

  (* A bad argument and a non-string key use independent reserves. The
     distinct causes need no exception allocation in this profile. *)
  Definition runtime (w : state) (err : option Id) := (base w err ∗ root γ internal)%I.

  Definition check : binding Σ Id (api_result unit Id).
  Proof.
    refine {| run := λ x Φ, run plan x (λ n, match n with
      | None => Φ (Raised internal)
      | Some fuel => run (loop fuel) (x,0%Z)
        (λ ok, Φ (if ok then Returned tt else Raised invalid))
      end) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand plan with "H").
    iIntros ([fuel|]) "H"; last by iApply "Hk".
    iApply (run_wand (loop fuel) with "H"). iIntros (ok) "H". by iApply "Hk".
  Defined.

  Definition validate := loan_binding check reply.

  Lemma realize_check : realizable check.
  Proof.
    iIntros (x Φ) "H".
    iMod (realize_read_dictionary γ η κ allowance x _ with "H") as ([fuel|]) "H";
      last by iExists (Raised internal).
    iMod (realize_scan query flag fuel (realize_read_dictionary γ η κ cursor)
      (realize_read_dictionary γ η κ (string_key unicode)) (x,0%Z) _
      with "H") as (ok) "H". by iExists _.
  Qed.

  Lemma realize_validate : realizable validate.
  Proof. apply realize_loan; [apply realize_check|apply realize_graph_reply]. Qed.

  Lemma flag_correct : ⊢ classifier flag model base live_at.
  Proof.
    iIntros "!>" (key w err _) "Hw".
    iApply (read_current γ η κ δ target invalid (string_key unicode) key w err with "Hw").
    iIntros "Hw". by iFrame.
  Qed.

  Lemma check_correct x w :
    root γ x -∗ base w None -∗
    run check x (λ r, ⌜r = answer w x⌝ ∗ root γ x ∗ base w None)%I.
  Proof.
    iIntros "Hx Hw".
    iApply (read_current γ η κ δ target invalid allowance x w None with "Hw").
    iIntros "Hw". rewrite /allowance /verdict.
    destruct (stored_cells w x) as [xs|] eqn:Hx; last by iFrame.
    iPoseProof (scan_correct query flag model base receive live_at x w None xs Hx
      (S (length xs)) x ltac:(lia) with "[] [] [Hx] Hw") as "H".
    { iApply (select_correct γ η κ δ target invalid model (λ _ _, eq_refl)). }
    { iApply flag_correct. }
    { by iFrame. }
    iApply (run_wand (loop (S (length xs))) with "H").
    iIntros (ok) "(-> & [_ Hx] & Hw)". by iFrame.
  Qed.

  Lemma validate_correct : ⊢ generic_keyword_spec model runtime receive validate.
  Proof.
    iIntros "!>" (p x w) "[-> Hx] [Hw Hi]".
    iPoseProof (check_correct x w with "Hx Hw") as "H".
    iApply (run_wand check with "H").
    iIntros (r) "(-> & Hx & Hw)".
    iDestruct (reserve_live with "Hw") as %Hinvalid.
    iDestruct (owned_live with "Hw Hi") as %Hinternal.
    iPoseProof (run_graph_reply γ δ (λ _ : unit, @None Id) heap
      (extra γ η κ target invalid) w (answer w x) with "Hw") as "H".
    { intros y. rewrite /verdict. destruct (stored_cells w x) as [xs|].
      - destruct (keys_match _ _ _); [discriminate|by intros [= <-]].
      - by intros [= <-]. }
    iApply (run_wand reply with "H"). iIntros (out) "(-> & _ & Hw)".
    iExists w. iSplit.
    - iPureIntro. by apply verdict_at.
    - rewrite /runtime. by iFrame.
  Qed.

  Lemma perform x w :
    root γ x -∗ runtime w None ==∗ ∃ r,
      ⌜r = answer w x⌝ ∗ root γ x ∗ runtime w (pending r).
  Proof.
    iIntros "Hx Hw".
    iPoseProof (run_unary_known runtime receive (validate_keywords model) validate
      x x w (answer w x) w (λ r after, proj1 (verdict_at unicode invalid internal w x r after))
      with "[] [Hx] Hw") as "H".
    { iApply validate_correct. }
    { by iFrame. }
    iMod (realize_validate x _ with "H") as (r ->) "[[_ Hx] Hw]".
    iModIntro. iExists (answer w x). by iFrame.
  Qed.
End Keywords.
