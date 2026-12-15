From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadAPI AsyncExc.
From SnakeEyes.Iris Require Import Contract.

Section Requests.
  Context {Σ : gFunctors} {W I O E A P V : Type} `{Countable Native, Countable T, Countable D}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable ops : async_model W T I O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable argument : P -> option O -> iProp Σ.
  Variable number : A -> Z -> Prop.
  Variable matched : V -> bool -> Prop.
  Implicit Types (t : T) (i : I) (k : A) (p : P) (key : Z) (next : option O)
    (w : W) (err : option E) (v : V).

  Definition request_post t i key next err w v : iProp Σ :=
    (∃ hit after, ⌜request model worker ops t i key next err w hit after⌝ ∗
      ⌜matched v hit⌝ ∗ runtime after err)%I.

  (* The caller keeps its own reference. The queued object is retained
     separately by the runtime until displaced or delivered. *)
  Definition async_spec (entry : binding Σ (A * P) V) : iProp Σ :=
    (□ ∀ k p t i key next err w, ⌜number k key⌝ -∗
      ⌜may_request model worker ops t i key w⌝ -∗ argument p next -∗ runtime w err -∗
      run entry (k,p) (λ v, argument p next ∗ request_post t i key next err w v))%I.

  Definition cancel_spec (entry : binding Σ A V) : iProp Σ :=
    (□ ∀ k t i key err w, ⌜number k key⌝ -∗
      ⌜may_request model worker ops t i key w⌝ -∗ runtime w err -∗
      run entry k (request_post t i key None err w))%I.

  Definition cancel_post t i key next err w v : iProp Σ :=
    (∃ hit mid, ⌜request model worker ops t i key next err w hit mid⌝ ∗
      request_post t i key None err mid v)%I.

  Lemma cancel_call entry null k t i key err w :
    number k key -> may_request model worker ops t i key w ->
    async_spec entry -∗ argument null None -∗ runtime w err -∗
    run entry (k,null) (request_post t i key None err w).
  Proof.
    iIntros (Hkey Hcan) "#Hapi Hnull Hw".
    iApply (run_wand with "(Hapi [//] [//] Hnull Hw)"). by iIntros (v) "[_ H]".
  Qed.

  (* The second lookup is performed afresh in the world returned by the
     first call. Even with the same raw key the selected state can change. *)
  Lemma replace_and_cancel entry null k p t i key next err w :
    number k key -> may_request model worker ops t i key w ->
    (∀ hit mid, request model worker ops t i key next err w hit mid -> protected ops i key mid) ->
    async_spec entry -∗ argument p next -∗ argument null None -∗ runtime w err -∗
    run entry (k,p) (λ _, run entry (k,null) (λ v, argument p next ∗ cancel_post t i key next err w v))%I.
  Proof.
    iIntros (Hkey Hcan Hsafe) "#Hapi Hp Hnull Hw".
    iApply (run_wand with "(Hapi [//] [//] Hp Hw)"). iIntros (v) "[Hp H]".
    iDestruct "H" as (hit mid Hrequest) "[_ Hw]".
    have Hnext : may_request model worker ops t i key mid :=
      conj (proj1 Hrequest) (Hsafe _ _ Hrequest).
    iPoseProof (cancel_call _ _ _ _ _ _ _ _ Hkey Hnext with "Hapi Hnull Hw") as "H".
    iApply (run_wand with "H"). iIntros (r) "H". iFrame "Hp". iExists hit, mid. by iFrame.
  Qed.

  Lemma known_miss t i key next err w v :
    (∀ scanned, snapshot ops i key w scanned -> first_target key (search_order ops scanned i) = None) ->
    request_post t i key next err w v -∗
    ⌜matched v false⌝ ∗ ∃ after, ⌜snapshot ops i key w after⌝ ∗ runtime after err.
  Proof.
    iIntros (Habsent) "H". iDestruct "H" as (hit after Hrequest) "[%Hv Hw]".
    destruct Hrequest as (_ & scanned & Hscan & Hout). rewrite (Habsent _ Hscan) in Hout.
    destruct Hout as [-> ->]. iSplit; first done. iExists scanned. by iFrame.
  Qed.
End Requests.
