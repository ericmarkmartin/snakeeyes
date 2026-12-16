From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Conversion Integral
  MethodIndex IndexedInteger IndexedResult.

(* These are the effective flags and operations of a runtime. The
   nb_int worker may be a native slot or a Python special method.
   PyNumber_Long, PyNumber_Index and the final check on __trunc__
   share the integer representation, copy and release operations. *)
Record integral_methods (W O E : Type) := IntegralMethods {
  indices : indexed_integer W O E;
  flags : W -> O -> number_feature -> bool;
  invoke_int : O -> effect W O E;
  reject_int : O -> W -> E -> W -> Prop;
  warn_int : O -> effect W unit E;
  reject_trunc : O -> W -> E -> W -> Prop
}.
Arguments IntegralMethods {W O E} _ _ _ _ _ _.
Arguments indices {W O E} _.
Arguments flags {W O E} _.
Arguments invoke_int {W O E} _.
Arguments reject_int {W O E} _.
Arguments warn_int {W O E} _.
Arguments reject_trunc {W O E} _.

Section Methods.
  Context {W O E : Type}.
  Variable p : integral_methods W O E.
  Local Notation m := (indices p).
  Local Notation ints := (base m).
  Local Notation drop := (release m).
  Implicit Types (x tmp y : O) (n : Z) (w mid ready after : W).

  (* Reuse only the result validation part of the __index__ protocol.
     Slot selection and the missing-method diagnostic belong to the
     caller. A strict subclass cannot become an exact builtin while
     the warning handler runs. Its other state may change. *)
  Definition int_validation : index_protocol W O E := {|
    numbers := ints;
    missing_index := λ _ _ _ _, False;
    invalid_index := reject_int p;
    warn_subclass := λ obj w out after,
      warn_int p obj w out after /\
      match out with Returned _ => ~exact_integer ints after obj | Raised _ => True end;
    release_index := drop
  |}.
  Definition int_acquire x := chain (invoke_int p x) (validate_index int_validation).
  Definition int_engine := IndexedInteger ints int_acquire drop.
  Definition int_method := public_index int_engine.

  Lemma int_payload : acquired_payload int_engine.
  Proof.
    intros x tmp n w mid H. apply chain_returned in H as (obj & first & _ & Hvalid).
    apply valid_index in Hvalid as [He [_ Hn]]. cbn in He. by subst.
  Qed.

  Lemma int_exact x w y after :
    preserves_copy m -> int_method x w (Returned y) after ->
    exact_integer ints after y /\ exists n, integer_payload ints after y = Some n.
  Proof.
    intros Hcopy H. destruct (index_value_exact int_engine x w y after int_payload Hcopy H)
      as [He (tmp & n & mid & _ & Hn)]. split; first done. by exists n.
  Qed.

  Lemma direct_int x tmp w n mid :
    effect_at (invoke_int p x) w (Returned tmp) mid ->
    integer_payload ints mid tmp = Some n -> exact_integer ints mid tmp ->
    effect_at (int_method x) w (Returned tmp) mid.
  Proof.
    intros Hrun Hn He. apply (exact_answer int_engine x tmp n w mid); last done.
    eapply chain_success_at; first exact Hrun. intros out after.
    apply exact_index; done.
  Qed.

  Lemma invalid_int x tmp w mid out after :
    effect_at (invoke_int p x) w (Returned tmp) mid ->
    integer_payload ints mid tmp = None ->
    int_method x w out after <->
      exists e ready, out = Raised e /\ reject_int p tmp mid e ready /\
        drop tmp (Some e) ready after.
  Proof.
    intros Hrun Hn. unfold int_method, public_index.
    cbn [index int_engine]. rewrite /int_acquire chain_assoc (chain_at _ _ _ _ _ Hrun).
    split.
    - intros (r & a & Hvalid & Hrest).
      apply (non_integer_index int_validation tmp mid _ _ Hn) in Hvalid as (e & ready & -> & He & Hd).
      destruct Hrest as [-> ->]. by exists e,ready.
    - intros (e & ready & -> & He & Hd).
      exists (Raised e), after. split; last done.
      apply (proj2 (non_integer_index int_validation tmp mid _ _ Hn)). by exists e,ready.
  Qed.

  Lemma subclass_int x tmp n w mid out after :
    effect_at (invoke_int p x) w (Returned tmp) mid ->
    integer_payload ints mid tmp = Some n -> ~exact_integer ints mid tmp ->
    int_method x w out after <->
    (exists e ready, out = Raised e /\ warn_int p tmp mid (Raised e) ready /\
      drop tmp (Some e) ready after) \/
    exists next, warn_int p tmp mid (Returned tt) next /\
      ~exact_integer ints next tmp /\ integer_payload ints next tmp = Some n /\
      copy_integer m tmp n next out after.
  Proof.
    intros Hrun Hn Hsub. unfold int_method, public_index.
    cbn [index int_engine]. rewrite /int_acquire chain_assoc (chain_at _ _ _ _ _ Hrun).
    split.
    - intros (r & a & Hvalid & Hrest).
      apply (subclass_index int_validation tmp mid n _ _ Hn Hsub) in Hvalid
        as [[-> [[Hwarn Hstill] Hn']] | (e & ready & -> & [Hwarn _] & Hd)].
      + destruct Hrest as [[He _]|[_ Hcopy]]; first contradiction.
        right. by exists a.
      + destruct Hrest as [-> ->]. left. by exists e,ready.
    - intros [(e & ready & -> & Hwarn & Hd)|(next & Hwarn & Hstill & Hn' & Hcopy)].
      + exists (Raised e), after. split; last done.
        apply (proj2 (subclass_index int_validation tmp mid n _ _ Hn Hsub)). right. by exists e, ready.
      + exists (Returned (tmp,n)), next. split; last by right.
        apply (proj2 (subclass_index int_validation tmp mid n _ _ Hn Hsub)). by left.
  Qed.

  (* After dropping the __trunc__ callable, re-read the class of its
     result. A strict integer subclass is copied without another
     warning. Any other integral must implement the index protocol. *)
  Definition recover_integral tmp : effect W O E := λ w,
    if flags p w tmp HasIndex then public_index m tmp w
    else reject (reject_trunc p tmp) w.
  Definition truncated tmp : effect W O E := λ w,
    match integer_payload ints w tmp with
    | Some n => normalize m (tmp,n) w
    | None => cleanup drop tmp (recover_integral tmp) w
    end.

  Lemma truncated_exact tmp n w :
    integer_payload ints w tmp = Some n -> exact_integer ints w tmp ->
    effect_at (truncated tmp) w (Returned tmp) w.
  Proof.
    intros Hn He out after. rewrite /truncated Hn.
    split; [intros [[_ H]|[Hbad _]]; [done|contradiction]|by left].
  Qed.

  Lemma truncated_subclass tmp n w :
    integer_payload ints w tmp = Some n -> ~exact_integer ints w tmp ->
    forall out after, truncated tmp w out after <-> copy_integer m tmp n w out after.
  Proof.
    intros Hn Hsub out after. rewrite /truncated Hn.
    split; [intros [[Hbad _]|[_ H]]; [contradiction|done]|by right].
  Qed.

  Lemma truncated_index tmp w out after :
    integer_payload ints w tmp = None -> flags p w tmp HasIndex = true ->
    truncated tmp w out after <->
      exists mid, public_index m tmp w out mid /\ drop tmp (pending out) mid after.
  Proof.
    intros Hn Hi. by rewrite /truncated Hn /cleanup /recover_integral Hi.
  Qed.

  Lemma truncated_invalid tmp w out after :
    integer_payload ints w tmp = None -> flags p w tmp HasIndex = false ->
    truncated tmp w out after <->
      exists e mid, out = Raised e /\ reject_trunc p tmp w e mid /\
        drop tmp (Some e) mid after.
  Proof.
    intros Hn Hi. rewrite /truncated Hn /cleanup /recover_integral Hi.
    split.
    - intros (mid & (e & -> & He) & Hd). by exists e,mid.
    - intros (e & mid & -> & He & Hd). exists mid. split; last done. by exists e.
  Qed.

  Definition preserves_recovered := forall tmp w y mid after n,
    integer_payload ints w tmp = None -> flags p w tmp HasIndex = true ->
    public_index m tmp w (Returned y) mid ->
    exact_integer ints mid y -> integer_payload ints mid y = Some n ->
    drop tmp None mid after ->
    exact_integer ints after y /\ integer_payload ints after y = Some n.

  Lemma truncated_result tmp w y after :
    acquired_payload m -> preserves_copy m -> preserves_recovered ->
    truncated tmp w (Returned y) after ->
    exact_integer ints after y /\ exists n, integer_payload ints after y = Some n.
  Proof.
    intros Ha Hcopy Hstable. rewrite /truncated.
    destruct (integer_payload ints w tmp) as [n|] eqn:Hn.
    - intros [[He [[= ->] ->]]|[_ [ready [Hmake Hd]]]].
      + split; first done. by exists n.
      + destruct (Hcopy tmp n w y ready after Hmake Hd) as [He Hn'].
        split; first done. by exists n.
    - rewrite /cleanup /recover_integral. destruct (flags p w tmp HasIndex) eqn:Hi.
      + intros (mid & Hget & Hd).
        destruct (index_value_exact m tmp w y mid Ha Hcopy Hget)
          as [He (obj & n & first & _ & Hn')].
        destruct (Hstable tmp w y mid after n Hn Hi Hget He Hn' Hd) as [He' Hn''].
        split; first done. by exists n.
      + intros (mid & (e & Hbad & _) & _). discriminate.
  Qed.
End Methods.
