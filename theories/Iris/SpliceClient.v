From Stdlib Require Import List ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed Slices SequenceStorage
  GraphCollection GraphList GraphSplice SplicePreparation.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase Realization GraphList
  Slices GraphListRelease GraphSplice SplicePreparation.

Section Client.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable space : splice_capacity cfg.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation store := (managed cfg γ η δ ζ).
  Local Notation hold := (root γ).
  Local Notation optional := (accepted_ref hold).
  Local Notation entries := (api_result (list Id) Id).
  Local Notation active := (GraphList.runtime cfg γ η δ ζ).
  Local Notation args := (option Id * Z * Z * option Id)%type.
  Local Notation status := (api_result unit Id).
  Variable convert : binding Σ (Id * option Id) entries.
  Variable drop : binding Σ Id unit.
  Local Notation edit := (worker cfg space γ η δ ζ drop).
  Implicit Types (w after : state) (rs : gmultiset Id) (x : Id) (i j : Z)
    (h : sequence_header Id) (input : option Id) (xs : list Id) (out : status).

  (* Bounds are kept as signed values across the iterable conversion.
     The worker resolves the receiver again in the returned world. *)
  Definition setter : binding Σ args status.
  Proof.
    refine {| run := λ a Φ,
      match a.1.1.1 with
      | None => False%I
      | Some x => run convert (x,a.2) (λ r,
          match r with
          | Returned ys => run edit (x,a.1.1.2,a.1.2,ys) Φ
          | Raised e => Φ (Raised e)
          end)
      end |}.
    iIntros ([[[[x|] i] j] input] Φ Ψ) "H Hk"; last done.
    iApply (run_wand convert with "H"). iIntros ([ys|e]) "H".
    - by iApply (run_wand edit with "H Hk").
    - by iApply "Hk".
  Defined.

  Lemma realize_setter :
    realizable convert -> realizable drop -> realizable setter.
  Proof.
    iIntros (Hconvert Hdrop [[[ [x|] i] j] input] Φ) "H"; last done.
    iMod (Hconvert (x,input) _ with "H") as ([ys|e]) "H".
    - by iApply (realize_worker cfg space γ η δ ζ drop Hdrop (x,i,j,ys)).
    - by iExists (Raised e).
  Qed.

  Variable base : slice_model state Id Id.
  Variable R : gmultiset Id -> Id -> state -> state -> Prop.
  Variable domain : Id -> option Id -> Prop.
  Local Notation m := (GraphSplice.model cfg space base).
  Local Notation implementation := (spec cfg space γ η δ ζ base domain convert).
  Local Notation policy := (drops cfg γ η δ ζ R drop).

  Lemma run_setter w rs x h xs i j input :
    domain x input -> row w x h xs ->
    implementation -∗ policy -∗ hold x -∗ optional input -∗ store w rs None -∗
    run setter (Some x,i,j,input) (λ out, ∃ after,
      ⌜history cfg space base R w rs x i j input out after⌝ ∗ hold x ∗ optional input ∗
        store after rs (pending out))%I.
  Proof.
    iIntros (Hallow Hrow) "#Hconvert #Hdrop Hx Hy Hw".
    iPoseProof ("Hconvert" $! w rs x h xs input with "[//] [//] Hx Hy Hw") as "H".
    iApply (run_wand convert with "H"). iIntros ([ys|e]) "H";
      iDestruct "H" as (mid [Hprepare Hready]) "(Hx & Hy & Hw)".
    - destruct Hready as [Hys (hdr & current & Hcur)].
      iDestruct (GraphList.sound cfg γ η δ ζ _ _ _ with "Hw") as %(_ & Hok & Hclosed).
      have Hlive := published_items_live _ _ _ _ _ Hclosed (Hok _ _ _ Hcur).
      iPoseProof (run_worker cfg space γ η δ ζ drop R mid rs x hdr current i j ys Hcur Hys
        with "Hdrop Hw") as "H".
      iApply (run_wand edit with "H"). iIntros (out) "H".
      iDestruct "H" as (after Htrace) "Hw". iExists after. iFrame "Hx Hy Hw".
      iPureIntro. right. by exists ys,mid,hdr,current.
    - iExists mid. iFrame "Hx Hy Hw". iPureIntro. left. by exists e.
  Qed.

  Variable targets : Id -> Prop.
  Variable inputs : option Id -> Prop.

  Definition receiver p x := (⌜p = Some x /\ targets x⌝ ∗ hold x)%I.
  Definition argument q input := (⌜q = input /\ inputs input⌝ ∗ optional input)%I.

  Lemma set_contract :
    (forall x input, targets x -> inputs input -> domain x input) ->
    implementation -∗ policy -∗
    set_spec m active receiver argument (@eq Z) true setter.
  Proof.
    iIntros (Hallow) "#Hconvert #Hdrop !>". iIntros (p i j q x a b y w -> -> Htyped)
      "[%Hp Hx] [%Hq Hy] Hw".
    destruct Hp as [-> Ht]. destruct Hq as [-> Hi].
    destruct (Htyped eq_refl) as [xs Hxs].
    iDestruct "Hw" as (rs) "Hw".
    iDestruct (list_row cfg γ η δ ζ w rs None x xs Hxs with "Hw") as %[h Hrow].
    iPoseProof (run_setter _ _ _ _ _ a b _ (Hallow _ _ Ht Hi) Hrow
      with "Hconvert Hdrop Hx Hy Hw") as "H".
    iApply (run_wand setter with "H"). iIntros (out) "H".
    iDestruct "H" as (after Htrace) "(Hx & Hy & Hw)".
    iExists after. iSplit; first by iPureIntro; exact (erasure cfg space base R _ _ _ _ _ _ _ _ Htrace).
    iSplitL "Hx Hy"; first by iFrame. by iExists rs.
  Qed.
End Client.
