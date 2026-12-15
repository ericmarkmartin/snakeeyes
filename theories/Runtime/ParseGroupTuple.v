From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Indexed ParseUnits ParseGrouping ParseNested.

Fixpoint flat {A} (us : list A) :=
  match us with
  | [] => EndFields
  | a::rest => Field a (flat rest)
  end.

Lemma leaves_flat {A} (us : list A) : leaves (flat us) = us.
Proof. induction us; simpl; congruence. Qed.

Lemma members_flat {A} (us : list A) : members (flat us) = length us.
Proof. induction us; simpl; congruence. Qed.

Definition carry {E} (r : api_result unit E) : status E :=
  match r with
  | Returned _ => Returned tt
  | Raised e => Raised (Pending e)
  end.

Section Stable.
  Context {W O A Y E : Type} {max : Z}.
  Variable ops : sequence_ops W O E max.
  Variable m : unit_model W O A Y E.
  Variable t : O.
  Local Notation walk := (ParseNested.walk ops (immediate m)).
  Local Notation scan := (ParseUnits.scan m).

  (* The temporary reference may be unobservable, for example in a
     world abstracting counts for members of a live immutable tuple.
     These conditions apply only along reachable successful prefixes.
     A converter is still free to change the rest of the world. *)
  Fixpoint stable i (us : list A) xs (w : W) : Prop :=
    match us,xs with
    | [],[] => True
    | a::tail,x::rest =>
        (forall got mid, fetch ops t i w got mid <-> got = Returned x /\ mid = w) /\
        forall r mid, advance m a x w r mid ->
          (forall after, release ops x (unit_error r) mid after <-> after = mid) /\
          match r with
          | Raised _ => True
          | Returned _ => stable (S i) tail rest mid
          end
    | _,_ => False
    end.

  Definition regular us xs w :=
    (forall r mid, inspect ops (length us) t w r mid <-> r = Returned tt /\ mid = w) /\
    stable 0 us xs w.

  Lemma walk_exact i us xs w ps seen after :
    stable i us xs w ->
    walk (flat us) t i w ps seen after <->
      exists out, scan us xs w ps out after /\ seen = carry out.
  Proof.
    revert i xs w ps seen after.
    induction us as [|a us IH]; intros i [|x xs] w ps seen after H; try done.
    - split.
      + intros (-> & -> & ->). exists (Returned tt). split; [constructor|done].
      + intros (out & Hrun & ->). by inversion Hrun.
    - destruct H as [Hfetch Hstep].
      cbn [flat ParseNested.walk]. rewrite leaves_flat. split.
      + intros (got & ready & Hgot & Hrun). apply Hfetch in Hgot as [-> ->].
        destruct Hrun as (prefix & status & mid & released & Hfirst & Hrelease & Hrun).
        destruct Hfirst as (r & (v & Hv & ->) & -> & ->).
        destruct (Hstep v mid Hv) as [Hrel Htail].
        destruct v as [[y b]|[written e]]; apply Hrel in Hrelease; subst released.
        * destruct Hrun as (suffix & Hrun & ->).
          apply (IH _ _ _ _ _ _ Htail) in Hrun as (out & Hs & ->).
          exists out. split; last done. by eapply ScanNext; eauto.
        * destruct Hrun as (-> & -> & ->). exists (Raised e). split; last done.
          by eapply ScanStop.
      + intros (out & Hrun & ->). exists (Returned x),w.
        split; first by apply Hfetch.
        inversion Hrun as [|? ? ? ? ? written e ? Hv|? ? ? ? ? y b mid steps ? ? Hv Htail]; subst.
        * destruct (Hstep _ _ Hv) as [Hrel _].
          exists [FailedAt written],(Raised (Pending e)),after,after.
          split; first by exists (Raised (written,Pending e)); split; [exists (Raised (written,e))|].
          split; first by apply Hrel. done.
        * destruct (Hstep _ _ Hv) as [Hrel Hstable].
          exists [Wrote y b],(Returned tt),mid,mid.
          split; first by exists (Returned (y,b)); split; [exists (Returned (y,b))|].
          split; first by apply Hrel. exists steps. split; last done.
          apply (IH _ _ _ _ _ _ Hstable). by exists out.
  Qed.

  Theorem flat_equivalence us xs w r after :
    regular us xs w ->
    parse ops (immediate m) m (flat us) t w r after <-> convert_all m us xs w r after.
  Proof.
    intros [Hcheck Hstable]. rewrite /parse /ParseNested.group leaves_flat members_flat. split.
    - intros (ps & seen & mid & out & failed & (pre & ready & Hp & Hrun) & Hs & Hfinish & ->).
      apply Hcheck in Hp as [-> ->].
      apply (walk_exact _ _ _ _ _ _ _ Hstable) in Hrun as (v & Hscan & ->).
      destruct v as [[]|e]; destruct Hs as [-> ->]; [by exists ps,(Returned tt),mid|by exists ps,(Raised e),mid].
    - intros (ps & out & mid & Hscan & Hfinish & ->). exists ps,(carry out),mid,out,mid.
      split; last by destruct out as [[]|e].
      exists (Returned tt),w. split; first by apply Hcheck.
      apply (walk_exact _ _ _ _ _ _ _ Hstable). by exists out.
  Qed.
End Stable.
