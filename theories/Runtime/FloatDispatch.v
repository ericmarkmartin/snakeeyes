From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Methods DirectMethod
  MethodChange MethodIndex IndexedInteger Floating Conversion FloatMethods NumberFloat
  FloatSceneGraph FloatGraph.

Lemma invoked warning w x f :
  lookup_float w x = Some f ->
  effect_at (invoke_float (profile warning) x) w (reply f x w) (emit w (Invoke f x)).
Proof.
  intros Hf. exact (function_at methods float_name bad_input [] w x f _ _
    (direct _) Hf (λ _ _, iff_refl _)).
Qed.

Lemma selected warning w x f :
  lookup_float w x = Some f -> flags (profile warning) w x HasFloat = true.
Proof.
  intros Hf. change (bool_decide (is_Some (lookup_float w x)) = true).
  apply bool_decide_eq_true. by exists f.
Qed.

Lemma source_dispatch warning w :
  as_raw warning source w = slot_double (profile warning) source w /\
  as_number warning source w = slot_float (profile warning) source w.
Proof.
  have Hflag := selected warning _ _ _ (proj1 (proj2 (effective_method w))).
  exact (nonfloat_dispatch (profile warning) no_number source w eq_refl eq_refl Hflag).
Qed.

Lemma overridden warning w x :
  exact (profile warning) w x = false -> lookup_float w x = Some replacement ->
  effect_at (as_number warning x) w (reply replacement x w) (emit w (Invoke replacement x)).
Proof.
  intros Hex Hf.
  have Hroute := float_priority (profile warning) no_number x w Hex (selected warning _ _ _ Hf).
  have Hi := invoked warning _ _ _ Hf. unfold as_number, effect_at. rewrite Hroute.
  destruct (policy w) eqn:Hpolicy.
  all: rewrite /reply Hpolicy in Hi *.
  all: try exact (exact_slot (profile warning) x (box_id Seven) w _ Hi eq_refl).
  exact (proj2 (invoked_error (profile warning) x w nested_error _ Hi)).
Qed.

Lemma after_install warning w : replaced w = true ->
  effect_at (as_number warning source) w (reply replacement source w)
    (emit w (Invoke replacement source)).
Proof.
  intros Hswap. apply overridden; first done.
  have H := proj1 (proj2 (effective_method w)). by rewrite Hswap in H.
Qed.

(* No recursion axiom or scheduling assumption is needed to cut off
   the nested warning. The new class method cannot return a subclass. *)
Lemma nested_independent w warning :
  replaced w = true -> forall out after,
    as_number ordinary source w out after <-> as_number warning source w out after.
Proof. intros H out after. by rewrite (after_install ordinary w H) (after_install warning w H). Qed.

Lemma strict_dispatch w :
  effect_at (unbox strict) w (Returned MinusOne) w /\
  effect_at (convert strict) w (reply replacement strict w) (emit w (Invoke replacement strict)).
Proof.
  split; first exact (double_priority (profile reenter) strict w MinusOne eq_refl).
  apply overridden; first done. apply strict_method.
Qed.

Definition index_seen w x := emit w (Invoke by_index x).
Definition index_done w x tmp n (answer : api_result atom nat) :=
  emit (emit (index_seen w x) (ToDouble (Some n))) (Release tmp (pending answer)).

Lemma index_acquired warning w x tmp n :
  lookup_index w x = Some by_index -> integer x = None ->
  reply by_index x w = Returned tmp -> integer tmp = Some n ->
  effect_at (index (indices (profile warning)) x) w (Returned (tmp,n)) (index_seen w x).
Proof.
  intros Hindex Hnone Hreply Hint.
  have Hcall := function_at methods index_name bad_input [] w x by_index
    (reply by_index x w) (index_seen w x) (direct _) Hindex (λ _ _, iff_refl _).
  rewrite Hreply in Hcall.
  change (effect_at (method_index methods protocol x) w (Returned (tmp,n)) (index_seen w x)).
  unfold effect_at, method_index.
  change (Integral.integer_payload (numbers protocol) w x) with (integer x). rewrite Hnone.
  eapply chain_success_at; first exact Hcall.
  intros out last. apply (exact_index protocol tmp _ n out last); first exact Hint.
  by exists n.
Qed.

Lemma indexed_raw w x tmp n :
  (x = small \/ x = huge) -> reply by_index x w = Returned tmp -> integer tmp = Some n ->
  effect_at (index_double (profile reenter) x) w (long_reply (Some n))
    (index_done w x tmp n (long_reply (Some n))).
Proof.
  intros Hx Hreply Hp.
  have Hnone : integer x = None by destruct Hx as [->| ->].
  have Hcall := index_acquired reenter w x tmp n (proj2 (index_method w x Hx)) Hnone Hreply Hp.
  intros out last. rewrite (indexed_value (profile reenter) x w tmp n _ _ _ (matching reenter) Hcall).
  split.
  - by intros (ready & [-> ->] & ->).
  - intros [-> ->]. by exists (emit (index_seen w x) (ToDouble (Some n))).
Qed.

Lemma index_routes w x :
  (x = small \/ x = huge) ->
  unbox x w = index_double (profile reenter) x w /\
  convert x w = chain (index_double (profile reenter) x) (boxed (profile reenter)) w.
Proof.
  intros Hx. destruct (index_method w x Hx) as [Hfloat Hindex].
  have Hpayload : payload x = None by destruct Hx as [->| ->].
  have Hexact : exact (profile reenter) w x = false by destruct Hx as [->| ->].
  have Hf : flags (profile reenter) w x HasFloat = false.
  { change (bool_decide (is_Some (lookup_float w x)) = false).
    rewrite Hfloat. done. }
  have Hi : flags (profile reenter) w x HasIndex = true.
  { change (bool_decide (is_Some (integer x)) || bool_decide (is_Some (lookup_index w x)) = true).
    rewrite Hindex. apply orb_true_intro. by right. }
  split.
  - have Hnone : has_float (profile reenter) w x = false.
    { change (match payload x with Some _ => true | None => false end = false).
      by rewrite Hpayload. }
    by rewrite /unbox /as_raw /number_double Hnone /convert_double Hf Hi.
  - by rewrite /convert /as_number /number_float Hexact Hf Hi.
Qed.

Definition small_end w := index_done w small negative (-1)%Z (Returned MinusOne).
Definition huge_end w := index_done w huge oversized (2^4096)%Z (Raised overflow).

Lemma small_result w :
  effect_at (unbox small) w (Returned MinusOne) (small_end w) /\
  effect_at (convert small) w (Returned (box_id MinusOne)) (emit (small_end w) (Box MinusOne)).
Proof.
  have Hx := or_introl (B:=small = huge) (eq_refl small).
  destruct (index_routes w small Hx) as [Hr Hc].
  have H := indexed_raw w small negative (-1)%Z Hx eq_refl eq_refl.
  unfold effect_at. rewrite Hr Hc. split; first exact H.
  eapply chain_success_at; first exact H. apply boxes.
Qed.

Lemma huge_result w :
  effect_at (unbox huge) w (Raised overflow) (huge_end w) /\
  effect_at (convert huge) w (Raised overflow) (huge_end w).
Proof.
  have Hx := or_intror (A:=huge = small) (eq_refl huge).
  destruct (index_routes w huge Hx) as [Hr Hc].
  have H := indexed_raw w huge oversized (2^4096)%Z Hx eq_refl eq_refl.
  unfold effect_at. rewrite Hr Hc. split; first exact H.
  eapply chain_error_at. exact H.
Qed.
