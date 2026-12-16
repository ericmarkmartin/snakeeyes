From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Attributes CheckGraph GraphEdit Dispatch
  Methods Result Effects EffectTrace Conversion Integral MethodIndex IndexedInteger
  IndexedResult IntegralMethods TruncMethod NumberLong.
From SnakeEyes.Runtime Require Import TruncGraph.

Definition slot_reply w x : api_result nat nat * scene :=
  match lookup_index w x with
  | Some _ => (index_result w, emit w Index)
  | None => (Raised type_error, w)
  end.
Definition index_reply w x :=
  if integer x then (Returned x,w) else slot_reply w x.

Lemma index_slot x w :
  effect_at (call_index methods protocol x) w (slot_reply w x).1 (slot_reply w x).2.
Proof.
  intros out after. unfold slot_reply. destruct (lookup_index w x) as [d|] eqn:Hlookup.
  - have Htarget : direct_target methods d x w = Some (Target d (Some x)).
    { rewrite /lookup_index /find_special /class_field in Hlookup.
      change (match heap w !! x with
              | Some (Some _) => Some (Target d (Some x)) | _ => None end = Some (Target d (Some x))).
      change (graph attrs w) with (heap w) in Hlookup.
      by destruct (heap w !! x) as [[r|]|]. }
    split.
    + intros Hcall. have Hbody := known_slot Hlookup Hcall.
      have H := proj1 (direct_call methods [] d x w out after _ Htarget) Hbody.
      change (exists mid, (out = index_result w /\ mid = emit w Index) /\ after = mid) in H.
      by destruct H as (mid & [-> ->] & ->).
    + intros [-> ->]. eapply Dispatch; first exact Hlookup.
      apply (proj2 (direct_call methods [] d x w _ _ _ Htarget)). by exists (emit w Index).
  - split.
    + intros Hcall. have Hfailure := missing_slot Hlookup Hcall.
      change (exists e, out = Raised e /\ e = type_error /\ after = w) in Hfailure.
      by destruct Hfailure as (e & -> & -> & ->).
    + intros [-> ->]. eapply Missing; first exact Hlookup. done.
Qed.

Lemma indexed_integer x w n :
  payload x = Some n -> effect_at (public_index engine x) w (Returned x) w.
Proof.
  intros Hn. apply (exact_answer engine x x n w w).
  - intros out after. exact (integer_index methods protocol x w n out after Hn).
  - exists n. exact Hn.
Qed.

Lemma indexed_noninteger x w :
  payload x = None -> effect_at (public_index engine x) w (slot_reply w x).1 (slot_reply w x).2.
Proof.
  intros Hn. have Hi := index_slot x w.
  unfold public_index.
  change (index engine x) with (λ k, match payload x with
     | Some n => succeed (x,n) k
     | None => chain (call_index methods protocol x) (validate_index protocol) k
     end).
  rewrite Hn.
  have Hanswer : (slot_reply w x).1 = Returned ninety_one \/ exists e, (slot_reply w x).1 = Raised e.
  { unfold slot_reply. destruct (lookup_index w x).
    - unfold index_result. destruct (policy w); by eauto.
    - by eauto. }
  destruct Hanswer as [Hok|(e & He)].
  - rewrite Hok in Hi *. eapply chain_success_at.
    + eapply chain_success_at; first exact Hi.
      intros out after. apply (exact_index protocol ninety_one _ 91%Z out after); first done.
      by exists 91%Z.
    + intros out after. split.
      * intros [[_ H]|[Hbad _]]; first done. exfalso. apply Hbad. by exists 91%Z.
      * intros H. left. split; last done. by exists 91%Z.
  - rewrite He in Hi *. by apply chain_error_at, chain_error_at.
Qed.

Lemma index_exact x w :
  effect_at (public_index engine x) w (index_reply w x).1 (index_reply w x).2.
Proof.
  unfold index_reply, integer. destruct (bool_decide (is_Some (payload x))) eqn:Hx.
  - apply bool_decide_eq_true in Hx as [n Hx]. exact (indexed_integer x w n Hx).
  - apply bool_decide_eq_false in Hx. apply indexed_noninteger. by apply eq_None_not_Some.
Qed.

Lemma int_failure x w : effect_at (int_method profile x) w (Raised type_error) w.
Proof.
  apply chain_error_at, chain_error_at. intros out after. split.
  - by intros (e & -> & -> & ->).
  - intros [-> ->]. by exists type_error.
Qed.

Lemma receiver_route w : long_route profile receiver w = OtherInput.
Proof.
  change ((if integer receiver then AlreadyExact else if integer receiver then IntMethod
    else if integer receiver || bool_decide (is_Some (lookup_index w receiver))
      then IndexMethod else OtherInput) = OtherInput).
  rewrite receiver_index. done.
Qed.

Definition bound m := emit (start m) (Bind original).
Definition warned m := emit (bound m) Warning.
Definition called m := emit (warned m) (Invoke captured).
Definition detached m := emit (called m) (Unbind None).
Definition first_result m : api_result nat nat :=
  match m with
  | Normal => Returned ninety_one
  | BadGetter => Raised getter_error
  | Promote => Raised warning_error
  | BadBody => Raised body_error
  | NotIntegral => Raised type_error
  | BadIndex => Raised index_error
  end.
Definition first_scene m :=
  match m with
  | BadGetter => bound m
  | Promote => emit (warned m) (Unbind (Some warning_error))
  | BadBody => emit (called m) (Unbind (Some body_error))
  | NotIntegral => emit (detached m) (Release provisional (Some type_error))
  | _ => emit (emit (detached m) Index) (Release provisional (pending (first_result m)))
  end.

Lemma installed_late m :
  lookup_index (called m) provisional = None /\
  lookup_index (detached m) provisional =
    match m with NotIntegral => None | _ => Some index_function end.
Proof. rewrite !provisional_index. by destruct m. Qed.

Lemma recover_index m :
  installed (detached m) = true ->
  effect_at (truncated profile provisional) (detached m) (index_result (detached m))
    (emit (emit (detached m) Index) (Release provisional (pending (index_result (detached m))))).
Proof.
  intros Hlate out after.
  have Hflag : flags profile (detached m) provisional HasIndex = true.
  { change (integer provisional ||
      bool_decide (is_Some (lookup_index (detached m) provisional)) = true).
    rewrite provisional_index Hlate. done. }
  have Hi := indexed_noninteger provisional (detached m) eq_refl.
  rewrite /slot_reply provisional_index Hlate in Hi.
  rewrite (truncated_index profile provisional (detached m) out after eq_refl Hflag).
  split.
  - intros (mid & Hget & Hd). apply Hi in Hget as [-> ->]. done.
  - intros [-> ->]. exists (emit (detached m) Index). split; last done. by apply Hi.
Qed.

Lemma reject_provisional :
  effect_at (truncated profile provisional) (detached NotIntegral)
    (Raised type_error) (first_scene NotIntegral).
Proof.
  intros out after.
  have Hflag : flags profile (detached NotIntegral) provisional HasIndex = false.
  { change (integer provisional ||
      bool_decide (is_Some (lookup_index (detached NotIntegral) provisional)) = false).
    rewrite provisional_index. done. }
  rewrite (truncated_invalid profile provisional (detached NotIntegral) out after eq_refl Hflag).
  split.
  - by intros (e & mid & -> & [-> ->] & ->).
  - intros [-> ->]. by exists type_error,(detached NotIntegral).
Qed.

Lemma after_unbind m :
  bind_result (start m) original = Returned captured ->
  warning_result (bound m) = Returned tt ->
  call_result (warned m) captured = Returned provisional ->
  forall out after, other receiver (start m) out after <->
    truncated profile provisional (detached m) out after.
Proof.
  intros Hg Hw Hc. apply (validate_after_drop methods profile warning failure receiver
    original captured provisional (start m) (bound m) (warned m) (called m) (detached m)).
  - exact (selected_receiver (start m)).
  - intros out after. by rewrite -Hg.
  - intros out after. by rewrite /warning Hw.
  - intros out after. by rewrite -Hc.
  - done.
Qed.

Theorem first_call m :
  effect_at (convert receiver) (start m) (first_result m) (first_scene m).
Proof.
  intros out after. unfold convert. rewrite (long_other profile other _ _ (receiver_route _)).
  destruct m.
  - rewrite (after_unbind Normal eq_refl eq_refl eq_refl).
    exact (recover_index Normal eq_refl out after).
  - by apply (descriptor_failure methods profile warning failure receiver original
      (start BadGetter) getter_error (bound BadGetter) (selected_receiver _)).
  - by apply (warning_failure methods profile warning failure receiver original captured
      (start Promote) (bound Promote) warning_error (warned Promote) (first_scene Promote)
      (selected_receiver _)).
  - by apply (call_failure methods profile warning failure receiver original captured
      (start BadBody) (bound BadBody) (warned BadBody) body_error (called BadBody)
      (first_scene BadBody) (selected_receiver _)).
  - rewrite (after_unbind NotIntegral eq_refl eq_refl eq_refl).
    exact (reject_provisional out after).
  - rewrite (after_unbind BadIndex eq_refl eq_refl eq_refl).
    exact (recover_index BadIndex eq_refl out after).
Qed.

Definition again w := emit w (Bind replacement).
Definition retry w := emit (again w) Warning.
Definition next_scene w := emit (retry w) (Invoke newer).
Definition second_scene := next_scene (first_scene Normal).

Theorem replaced_call w :
  replaced w = true -> policy w <> Promote ->
  effect_at (convert receiver) w (Returned seventy_two) (next_scene w).
Proof.
  intros Hr Hp out after. unfold convert. rewrite (long_other profile other _ _ (receiver_route _)).
  have Hlookup : lookup_trunc w receiver = Some replacement
    by rewrite selected_receiver Hr.
  have Hwarn : warning_result (again w) = Returned tt.
  { change (warning_result w = Returned tt). unfold warning_result.
    destruct (policy w); done. }
  have Hnext : forall r last, other receiver w r last <->
      truncated profile seventy_two (next_scene w) r last.
  { apply (validate_after_drop methods profile warning failure receiver
      replacement newer seventy_two w (again w) (retry w) (next_scene w) (next_scene w)
      Hlookup); try done.
    intros r last. by rewrite /warning Hwarn. }
  rewrite Hnext. apply (truncated_exact profile seventy_two 72%Z (next_scene w) eq_refl).
  by exists 72%Z.
Qed.

Theorem second_call :
  effect_at (convert receiver) (first_scene Normal) (Returned seventy_two) second_scene.
Proof. by apply replaced_call. Qed.

Definition after_replacement m := m = BadBody \/ m = NotIntegral \/ m = BadIndex.

Lemma retry_after_error m :
  after_replacement m ->
  (exists e, first_result m = Raised e) /\
  effect_at (convert receiver) (first_scene m) (Returned seventy_two)
    (next_scene (first_scene m)).
Proof.
  intros Hm. split.
  - destruct Hm as [->|[->| ->]]; by eexists.
  - apply replaced_call; by destruct Hm as [->|[->| ->]].
Qed.

Theorem captured_then_replaced :
  lookup_trunc (warned Normal) receiver = Some replacement /\
  lookup_index (called Normal) provisional = None /\
  lookup_index (detached Normal) provisional = Some index_function /\
  effect_at (convert receiver) (start Normal) (Returned ninety_one) (first_scene Normal) /\
  effect_at (convert receiver) (first_scene Normal) (Returned seventy_two) second_scene.
Proof.
  split; first apply selected_receiver.
  destruct (installed_late Normal) as [Hbefore Hafter]. split; first done. split; first done.
  split; [exact (first_call Normal)|exact second_call].
Qed.
