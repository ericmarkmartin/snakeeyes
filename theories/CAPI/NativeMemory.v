From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeCells NativeWitness NativeSegment NativeExtension.

Lemma heap_at_lock l ly v k h (P : lock_state -> Prop) :
  heap_at l ly v (λ lk, lk = k) h -> P k -> heap_at l ly v P h.
Proof.
  intros (Ha & Hl & Hlen & Hv) Hk. split; first done. split; first done. split; first done.
  unfold heap_lookup_loc in *. clear Hlen. revert Hv. generalize l.2.
  induction v as [|b vs IH]; intros a Hv; first done.
  destruct Hv as [(i & lk & Hb & Hi & ->) Hv]. split; last by apply IH.
  by exists i,k.
Qed.

(* For ordinary C reads keep both lock transitions and the actual
   intervening heap. Only return the raw bytes when the requested
   memory cast is the identity. *)
Definition unchanged_read (ot : op_type) (v : val) : test (mem_cast_id v ot).
Proof.
  destruct ot as [|it| |sl ots|ly]; [ | | |exact Rejected| ].
  - destruct (val_to_bool v) as [b|] eqn:H; last exact Rejected.
    refine (Accepted tt _). by eapply mem_cast_id_bool.
  - destruct (val_to_Z v it) as [z|] eqn:H; last exact Rejected.
    refine (Accepted tt _). by eapply mem_cast_id_int.
  - destruct (pointer v) as [l Hl|]; last exact Rejected.
    refine (Accepted tt _). subst v. apply mem_cast_id_loc.
  - (* Untyped copies keep poison and pointer provenance byte-for-byte. *)
    refine (Accepted tt _). by intros st.
Defined.

Definition read_value ot (mc : bool) addr σ (supply : list loc) :
    execution (to_rtexpr (Deref Na1Ord ot mc (Val addr))) σ.
Proof.
  destruct (pointer addr) as [l Hl|]; last exact Rejected.
  destruct (read_cell σ.(st_heap).(hs_heap) l (ot_layout ot) (RSt 0))
    as [v Hread|]; last exact Rejected.
  pose (mid := heap_fmap (heap_upd l v take_read) σ).
  destruct (read_cell mid.(st_heap).(hs_heap) l (ot_layout ot) (RSt 1))
    as [v' Hnext|]; last exact Rejected.
  destruct (unchanged_read ot v') as [_ Hid|]; last exact Rejected.
  refine (Accepted (Answer v' (heap_fmap (heap_upd l v' drop_read) mid) supply) _).
  subst addr. eapply stable_follow with (q := to_rtexpr (Deref Na2Ord ot mc (Val (val_of_loc l))))
    (τ := mid).
  - apply stable_head; first done. intros fs _ extra Hsep. split; first exact Hsep. unfold mid.
    rewrite -(update_extended _ _ v take_read (table_state σ fs) extra _ _ Hread (proj1 (proj2 (proj2 Hread)))).
    apply ExprStep. apply (DerefS Na1Ord _ l ot v (with_caller (table_state σ fs) extra) mc);
      first apply val_to_of_loc.
    apply at_extended. eapply heap_at_lock; first exact Hread. by exists 0%nat.
  - apply stable_head; first done. intros fs _ extra Hsep. split; first exact Hsep. cbn [final].
    rewrite -(update_extended _ _ v' drop_read (table_state mid fs) extra _ _ Hnext
      (proj1 (proj2 (proj2 Hnext)))).
    pose proof (DerefS Na2Ord (val_of_loc l) l ot v' (with_caller (table_state mid fs) extra) mc
      (val_to_of_loc _) (at_extended _ _ _ _ _ _
        (heap_at_lock _ _ _ _ _ _ Hnext (ex_intro _ 0%nat eq_refl)))) as Hstep.
    cbn beta iota zeta in Hstep. destruct mc; [rewrite Hid in Hstep|]; by apply ExprStep.
Defined.

Definition write_value rf ot addr v s σ :
    checked (λ τ, stable_segment (to_rtstmt rf (Assign Na1Ord ot (Val addr) (Val v) s)) σ
      (to_rtstmt rf s) τ).
Proof.
  destruct (pointer addr) as [l Hl|]; last exact Rejected.
  destruct (decide (length v = ly_size (ot_layout ot))) as [Hv|]; last exact Rejected.
  destruct (read_cell σ.(st_heap).(hs_heap) l (ot_layout ot) (RSt 0))
    as [old Hold|]; last exact Rejected.
  pose (mid := heap_fmap (heap_upd l old (λ _, WSt)) σ).
  destruct (read_cell mid.(st_heap).(hs_heap) l (ot_layout ot) WSt)
    as [held Hheld|]; last exact Rejected.
  refine (Accepted (heap_fmap (heap_upd l v (λ _, RSt 0)) mid) _).
  subst addr. eapply stable_follow with
    (q := to_rtstmt rf (Assign Na2Ord ot (Val (val_of_loc l)) (Val v) s)) (τ := mid).
  - apply stable_head; first done. intros fs _ extra Hsep. split; first exact Hsep. unfold mid.
    rewrite -(update_extended _ _ old (λ _, WSt) (table_state σ fs) extra _ _ Hold
      (proj1 (proj2 (proj2 Hold)))).
    apply StmtStep. apply (AssignS Na1Ord _ _ _ _ _ l old);
      [apply val_to_of_loc|done|by apply at_extended].
  - apply stable_head; first done. intros fs _ extra Hsep. split; first exact Hsep.
    rewrite -(update_extended _ _ v (λ _, RSt 0) (table_state mid fs) extra _ _ Hheld Hv).
    apply StmtStep. apply (AssignS Na2Ord _ _ _ _ _ l held);
      [apply val_to_of_loc|done|by apply at_extended].
Defined.
