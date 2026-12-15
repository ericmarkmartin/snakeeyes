From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.bi.lib Require Import fractional.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Scalars Refinement.

Section Shares.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation world := (sequence_state Id).
  Local Notation env := (environment Σ world Id).
  Implicit Types (x : Id) (w : world) (q : Qp) (header : sequence_header Id)
    (family : array_kind) (items : list Id) (Γ Δ : env).

  Definition share q header family items known : refinement Σ world Id :=
    λ w x, (published γ η x q header family items ∗
      ⌜slot_evidence w (sequence_class header) known⌝)%I.

  Lemma full_share header family items known :
    share 1 header family items known = sequence_type γ η header family items known.
  Proof. done. Qed.

  Lemma forget_slot q header family items known :
    refines (share q header family items known) (share q header family items None).
  Proof. by iIntros (w x) "[$ _]". Qed.

  Lemma share_split p q header family items known w x :
    share (p + q)%Qp header family items known w x ⊣⊢
    share p header family items known w x ∗ share q header family items known w x.
  Proof.
    rewrite /share (fractional_split _ _ p q (published_as_fractional γ η x _ header family items)).
    iSplit; [by iIntros "[[$ $] %Hslot]"|by iIntros "[[$ $] [$ _]]"].
  Qed.

  (* A full write permission excludes even a read share of the same
     payload. Two smaller views agree on the row they describe. *)
  Lemma full_share_exclusive x w q header family items known h f ys k :
    share 1 header family items known w x -∗ share q h f ys k w x -∗ False.
  Proof.
    iIntros "[[_ H1] _] [[_ H2] _]". iDestruct (ghost_map_elem_ne with "H1 H2") as %Hne.
    done.
  Qed.

  Lemma shares_agree x w p q header family items known h f ys k :
    share p header family items known w x -∗ share q h f ys k w x -∗
    ⌜header = h ∧ family = f ∧ items = ys⌝.
  Proof.
    iIntros "[[_ H1] _] [[_ H2] _]". iDestruct (ghost_map_elem_agree with "H1 H2") as %[=].
    done.
  Qed.

  Lemma share_half q header family items known w x :
    share q header family items known w x ⊣⊢
    share (q/2)%Qp header family items known w x ∗ share (q/2)%Qp header family items known w x.
  Proof. by rewrite -share_split Qp.div_2. Qed.
End Shares.


Section Access.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation model := (sequence_model limit fault).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation check := (typed_regs model γ δ objects aux).
  Local Notation view := (share γ η).
  Local Notation env := (environment Σ (sequence_state Id) Id).
  Implicit Types (x : Id) (q : Qp) (header : sequence_header Id) (family : array_kind)
    (items : list Id) (Γ Δ : env) (Q : postcondition Σ (sequence_state Id) Id).

  Lemma copy_share Γ Δ zs x q header family items known next Q :
    let half := view (q/2)%Qp header family items known in
    check ((x,half)::(Γ ++ (x,half)::Δ)) zs next Q ->
    check (Γ ++ (x,view q header family items known)::Δ) zs (Copy (length Γ) next) Q.
  Proof.
    intros half Hnext. eapply copy_split; last exact Hnext.
    intros w. by rewrite share_half.
  Qed.

  Lemma combine_shares Γ Δ zs x q header family items known body Q :
    let half := view (q/2)%Qp header family items known in
    check ((x,unknown)::(Γ ++ (x,view q header family items known)::Δ)) zs body Q ->
    check ((x,half)::(Γ ++ (x,half)::Δ)) zs body Q.
  Proof.
    intros half Hbody. eapply typed_pre; last exact Hbody.
    apply join_at_alias. intros w. rewrite /half -share_half. done.
  Qed.

  (* Any one local's read share suffices. The call preserves the
     entire environment because this length profile preserves its world. *)
  Lemma bind_share Γ zs i x q header family items k n next Q :
    Γ !! i = Some (x,view q header family items (Some k)) ->
    (match k with StoredLength => length items | Override answer => answer end) = n ->
    (Z.of_nat n <= limit)%Z ->
    check Γ (Z.of_nat n :: zs) next Q ->
    check Γ zs (BindLength i next) Q.
  Proof.
    intros Hi Hn Hbound Hnext.
    eapply bind_refinement with (x := x) (P := λ z, z = Z.of_nat n) (R := λ _, False).
    - by rewrite /names list_lookup_fmap Hi.
    - iIntros (w) "Hw Henv".
      iDestruct (local_refinement _ _ _ _ _ Hi with "Henv") as "[Hpub %Hslot]".
      iEval (rewrite state_store) in "Hw". iDestruct "Hw" as (rs) "[Hs _]".
      iDestruct (payload_lookup with "Hs Hpub") as %Hrow. iDestruct "Hs" as "[%Hvalid _]".
      iPureIntro. rewrite (published_length limit fault w x header family items k Hvalid Hrow Hslot)
        Hn (checked_value limit fault n Hbound). done.
    - done.
    - by intros z ->.
  Qed.
End Access.
