From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Dictionary Mutation DictTake.
From SnakeEyes.Iris Require Import Contract Effects Reference Dictionary Mutation.

Section Take.
  Context {Σ : gFunctors} {W O E H V : Type}.
  Variable reads : dict_model W O E.
  Variable writes : write_model W O E.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receive owns : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable null : V.
  Local Notation result := (api_result (option O) E).
  Local Notation item := (λ out : result, (encode_result id None out).1).
  Local Notation ref := (optional_owned denotes owns).
  Local Notation take := (take_item reads writes release).

  Definition take_post p q x key w value : iProp Σ :=
    (receive p x ∗ receive q key ∗
      ∃ out after, ⌜take x key w out after⌝ ∗
        ref (item out) value ∗ runtime after (pending out))%I.

  Definition take_next (remove : binding Σ (H * H) (api_result unit E))
      (drop : binding Σ V unit) p q x key w (out : result) : iProp Σ :=
    (∀ value, ref (item out) value -∗
      match out with
      | Returned (Some _) => run remove (p,q) (λ status,
          match status with
          | Returned _ => take_post p q x key w value
          | Raised _ => run drop value (λ _, take_post p q x key w null)
          end)
      | _ => take_post p q x key w null
      end)%I.

  (* Make the output reference available to the continuation only
     after the lookup has published it. The caller keeps the original
     value across deletion, including if a callback replaces it. *)
  Lemma run_take get remove drop p q x key w :
    denotes null None -> dictionary reads w x -> deletable reads writes x key w ->
    ref_spec reads runtime receive get -∗ delete_spec runtime receive writes DictWrite remove -∗
    release_spec runtime denotes owns release drop -∗
    receive p x -∗ receive q key -∗ runtime w None -∗
    run get (p,q) (take_next remove drop p q x key w).
  Proof.
    iIntros (Hnull Hd Hvalid) "#Hget #Hdel #Hdrop Hp Hq Hw".
    iPoseProof ("Hget" $! p q x key w with "[//] Hp Hq Hw") as "H".
    iApply (run_wand get with "H"). iIntros (out) "H".
    iDestruct "H" as (mid Hget) "[[Hp Hq] Hw]". iIntros (value) "Href".
    destruct out as [[v|]|e].
    - have Hmid := Hvalid v mid Hget.
      iPoseProof ("Hdel" $! p q x key mid with "[] Hp Hq Hw") as "H"; first done.
      iApply (run_wand remove with "H"). iIntros (status) "H".
      iDestruct "H" as (last Hdel) "[[Hp Hq] Hw]". destruct status as [[]|e].
      + rewrite /take_post. iFrame "Hp Hq". iExists (Returned (Some v)),last.
        iFrame. iPureIntro. by eapply take_success; eassumption.
      + iPoseProof ("Hdrop" $! value (Some v) last (Some e) with "Href Hw") as "H".
        iApply (run_wand drop with "H"). iIntros (u) "H".
        iDestruct "H" as (after Hdrop) "Hw". rewrite /take_post.
        iFrame "Hp Hq". iExists (Raised e),after. iFrame.
        iSplit; last done. iPureIntro. eapply take_delete_error; eassumption.
    - rewrite /take_post. iFrame "Hp Hq". iExists (Returned None),mid.
      iFrame. iSplit; last done. iPureIntro. by apply take_miss.
    - rewrite /take_post. iFrame "Hp Hq". iExists (Raised e),mid.
      iFrame. iSplit; last done. iPureIntro. by apply take_lookup_error.
  Qed.
End Take.
