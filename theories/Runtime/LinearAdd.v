From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Number Mutation SequenceStorage
  HashProbe SetInsertion SetAdd SetRemoval SetStorage SetCells SetPrefix SetChoice SetPatch
  LinearSet LinearSearch.

Section Install.
  Context `{Countable Id} {maximum : Z}.
  Variable common : hash_value maximum.
  Variables target negative empty_error : Id.
  Local Notation m := (probes common negative).
  Local Notation state := (set_world Id).
  Local Notation hash := (hash_value maximum).
  Local Notation good := (valid common target).
  Implicit Types (w : state) (x key : Id) (h : hash) (xs : list (option Id)).

  Local Notation addition := (backend (Id := Id)).
  Local Notation impl := (model common target negative empty_error).
  Implicit Types (t : hash_table Id) (slot : set_slot).

  (* Publication may temporarily consume the last unused bucket. *)
  Definition ready t xs := layout common t xs /\ fits t xs /\ NoDup (occupied xs).

  Lemma link_ready t xs key slot :
    valid_prefix common t xs -> destination xs slot -> key ∉ occupied xs ->
    ready (linked t slot key common) (install xs slot key) /\
      key :: members t ≡ₚ members (linked t slot key common).
  Proof.
    intros Hprefix Hdest Hfresh.
    destruct (destination_free common _ _ _ Hprefix Hdest) as [Hslot Hfree].
    destruct Hprefix as [Hl [Hcap Huniq]].
    have Hperm := members_link _ _ key common (layout_aligned _ _ _ Hl) Hslot Hfree.
    split; last done.
    have Hl' := link_layout _ _ _ _ key Hl Hdest.
    have Hfits : fits (linked t slot key common) (install xs slot key).
    { rewrite /fits /= (install_length _ _ _ Hdest). destruct slot; lia. }
    split; first done. split; first done.
    rewrite -(members_layout _ _ _ Hl' Hfits) -Hperm NoDup_cons.
    by rewrite (members_layout _ _ _ Hl ltac:(unfold fits; lia)).
  Qed.

  Lemma grow_ready t xs n :
    ready t xs -> valid_prefix common (expanded t n) xs /\ members (expanded t n) = members t.
  Proof.
    intros [Hl [Hfit Huniq]].
    have Hcap : (Z.of_nat (length xs) < capacity (expanded t n))%Z.
    { rewrite /expanded /=. unfold fits in Hfit. lia. }
    have Hl' : layout common (expanded t n) xs by exact Hl.
    split; first done.
    by rewrite (members_layout _ _ _ Hl' ltac:(unfold fits; lia))
      (members_layout _ _ _ Hl Hfit).
  Qed.

  Lemma no_growth t xs key slot :
    valid_prefix common t xs -> destination xs slot -> key ∉ occupied xs ->
    resize_request slot (linked t slot key common) = None ->
    valid_prefix common (linked t slot key common) (install xs slot key).
  Proof.
    intros Hprefix Hdest Hfresh Hreq.
    destruct (proj1 (link_ready t xs key slot Hprefix Hdest Hfresh)) as [Hl [Hfit Huniq]].
    split; first done. split; last done.
    destruct slot as [i|i].
    - rewrite /resize_request (fill_layout _ _ _ Hl Hfit) in Hreq.
      destruct (Z.ltb_spec0 (Z.of_nat (length (install xs (Unused i) key)) * 5)
        ((capacity (linked t (Unused i) key common) - 1) * 3)); [lia|discriminate].
    - rewrite (install_length _ _ _ Hdest) /=. exact (proj1 (proj2 Hprefix)).
  Qed.

  Definition staged w x key h slot :=
    overwrite w x (linked (table w x) slot key h).
  Definition finish w x (req : option Z) :=
    match req with Some n => grow w x n | None => w end.
  Definition request w x key h slot := resize_request slot (linked (table w x) slot key h).
  Definition updated w x key h slot :=
    finish (staged w x key h slot) x (request w x key h slot).
  Definition inserted w x key :=
    match choice common w x key common with
    | Some slot => updated w x key common slot
    | None => w
    end.

  Lemma published w x key h slot req after :
    registered w x ->
    publish m addition x key h slot w req after <->
      req = request w x key h slot /\ after = staged w x key h slot.
  Proof.
    intros Hreg. split.
    - intros [-> [_ ->]]. done.
    - intros [-> ->]. rewrite /publish /=. split; first done. split; last done.
      by rewrite /staged /overwrite /table (written _ _ _ Hreg).
  Qed.

  Lemma committed w x key h slot :
    registered w x ->
    effect_at (commit m addition x key h (Returned (Some slot))) w
      (Returned tt) (updated w x key h slot).
  Proof.
    intros Hreg out after. split.
    - intros (req & mid & Hlink & Hgrow). apply published in Hlink as [-> ->]; last done.
      rewrite /updated. by destruct (request w x key h slot).
    - intros [-> ->]. exists (request w x key h slot),(staged w x key h slot).
      split; first by apply published. rewrite /updated. by destruct (request w x key h slot).
  Qed.

  Lemma insert_at w x key :
    good w x -> effect_at (add_key impl x key) w (Returned tt) (inserted w x key).
  Proof.
    intros Hgood out after.
    etransitivity; first exact (SetAdd.insert_at m addition x key common w w _ w
      ltac:(by intros) (choose_at common target negative w x key common Hgood) out after).
    rewrite /inserted. destruct (choice common w x key common) as [slot|]; last done.
    exact (committed w x key common slot (proj1 (proj2 Hgood)) out after).
  Qed.

  Lemma staged_ready w x key slot :
    good w x -> choice common w x key common = Some slot ->
    balanced (current w x) [key]
      (SetPayload (linked (table w x) slot key common) (cursor w x)) [] /\
    registered (staged w x key common slot) x /\
    exists ys, ready (table (staged w x key common slot) x) ys /\
      (request w x key common slot = None ->
        valid_prefix common (table (staged w x key common slot) x) ys).
  Proof.
    intros [_ [Hreg [xs Hprefix]]] Hslot.
    have [Hdest Hfresh] := choice_slot _ _ _ _ _ _ Hprefix Hslot.
    have [Hready Hperm] := link_ready _ _ _ _ Hprefix Hdest Hfresh.
    split; first exact Hperm. split; first by apply registered_write.
    exists (install xs slot key).
    rewrite /staged /overwrite /table (written _ _ _ Hreg) /=.
    split; first exact Hready. exact (no_growth _ _ _ _ Hprefix Hdest Hfresh).
  Qed.

  Lemma stage_values w x key slot :
    good w x -> choice common w x key common = Some slot ->
    key :: members (table w x) ≡ₚ members (table (staged w x key common slot) x).
  Proof.
    intros Hx Hslot. have Hreg := proj1 (proj2 Hx).
    rewrite /staged /overwrite /table (written _ _ _ Hreg).
    exact (proj1 (staged_ready _ _ _ _ Hx Hslot)).
  Qed.

  Lemma updated_members w x key slot :
    good w x -> choice common w x key common = Some slot ->
    good (updated w x key common slot) x /\
      key :: members (table w x) ≡ₚ members (table (updated w x key common slot) x).
  Proof.
    intros Hx Hslot.
    have Hperm := stage_values _ _ _ _ Hx Hslot.
    destruct (staged_ready _ _ _ _ Hx Hslot) as [_ [Hreg [ys [Hready Hnone]]]].
    rewrite /updated /finish.
    destruct (request w x key common slot) as [n|] eqn:Hreq; last first.
    { split; last done. split; first exact (proj1 Hx). split; first done. by exists ys; apply Hnone. }
    have [Hprefix Hsame] := grow_ready _ _ n Hready.
    split.
    - split; first exact (proj1 Hx). split; first by apply registered_write.
      exists ys. rewrite /grow /overwrite /table (written _ _ _ Hreg). exact Hprefix.
    - rewrite /grow /overwrite /table (written _ _ _ Hreg) /= Hsame. exact Hperm.
  Qed.

  Lemma inserted_members w x key :
    good w x ->
    good (inserted w x key) x /\
    (if bool_decide (key ∈ members (table w x)) then inserted w x key = w
     else key :: members (table w x) ≡ₚ members (table (inserted w x key) x)).
  Proof.
    intros Hx. have Hmem := choice_member _ _ _ _ key Hx.
    rewrite /inserted. case_bool_decide as Hin.
    - by rewrite (proj2 Hmem Hin).
    - destruct (choice common w x key common) as [slot|] eqn:Hslot.
      + exact (updated_members _ _ _ _ Hx Hslot).
      + exfalso. by apply Hin; apply Hmem.
  Qed.

  Lemma insert_contains w x key :
    good w x -> effect_at (key_call impl (ContainsKey SetTable) x key)
      (inserted w x key) (Returned true) (inserted w x key).
  Proof.
    intros Hx. have [Hgood Hkeys] := inserted_members w x key Hx.
    have Hin : key ∈ members (table (inserted w x key) x).
    { destruct (decide (key ∈ members (table w x))) as [Hcase|Hcase].
      - rewrite (bool_decide_true _ Hcase) in Hkeys. by rewrite Hkeys.
      - rewrite (bool_decide_false _ Hcase) in Hkeys. rewrite -Hkeys. by left. }
    have Hresult := contains_at _ _ negative empty_error _ _ key Hgood.
    by rewrite (bool_decide_true _ Hin) in Hresult.
  Qed.
End Install.
