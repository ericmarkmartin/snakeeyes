From Stdlib Require Import Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Named Lowering Expression ExpressionEval ExpressionMachine
  ExpressionLower ExpressionFrame FrameCheck FramePositional.

(* A positional adapter closes over a prefix and forwards every supplied
   argument. Names are distinct, but the captured identities and later
   positional arguments may coincide arbitrarily. *)
Definition captured_arguments {Name} i n (params : list Name) :=
  (Expr.Constant <$> seq i n) ++ (Expr.Local <$> params).

Section Names.
  Context `{EqDecision Name}.

  Lemma resolve_formal (params : list Name) i x :
    NoDup params -> params !! i = Some x -> resolve x params = Some i.
  Proof.
    induction params as [|p params IH] in i |- *; first by rewrite lookup_nil.
    rewrite NoDup_cons. intros [Hfresh Hdup]. destruct i as [|i].
    - intros [= ->]. cbn [resolve]. by rewrite decide_True.
    - intros Hi. cbn [resolve]. rewrite decide_False; first by rewrite (IH i Hdup Hi).
      intros ->. apply Hfresh. by apply list_elem_of_lookup; exists i.
  Qed.

  Lemma supplied_parameters {Id} (params : list Name) (xs : list Id) :
    NoDup params -> length xs = length params ->
    supplied (zip params (body_inputs xs)) params xs.
  Proof.
    intros Hdup Hlen.
    have Hargs : length (body_inputs xs) = length params by rewrite /body_inputs length_fmap.
    apply Forall2_same_length_lookup. split; first done.
    intros i name x Hname Hx.
    have Hr : resolve name (zip params (body_inputs xs)).*1 = Some i.
    { rewrite fst_zip; last lia. by apply resolve_formal. }
    rewrite (resolve_fetch _ _ _ Hr) snd_zip; last lia.
    by rewrite /body_inputs list_lookup_fmap Hx.
  Qed.

  Lemma emit_parameters (scope : layout Name) names :
    NoDup (local_names scope) ->
    (∀ x, x ∈ names -> x ∈ local_names scope) ->
    is_Some (emit_each (emit_expression scope) (Expr.Local <$> names)).
  Proof.
    intros Hdup. induction names as [|x names IH]; intros Hin; first by eexists.
    destruct (list_elem_of_lookup_1 _ _ (Hin x ltac:(by left))) as [i Hi].
    destruct (IH ltac:(intros y Hy; apply Hin; by right)) as [rest Hrest].
    cbn [fmap list_fmap emit_each emit_expression].
    rewrite (resolve_formal _ _ _ Hdup Hi) Hrest. by eexists.
  Qed.

  Lemma emit_captured (params : list Name) c names i n :
    NoDup params -> i + n ≤ c ->
    is_Some (emit_each (emit_expression (Layout params c names)) (captured_arguments i n params)).
  Proof.
    intros Hdup. induction n as [|n IH] in i |- *; intros Hlen.
    - by apply emit_parameters.
    - destruct (IH (S i) ltac:(lia)) as [rest Hrest].
      cbn [captured_arguments seq fmap list_fmap app emit_each emit_expression constant_count].
      have Hi : Nat.ltb i c = true by apply Nat.ltb_lt; lia.
      rewrite Hi. unfold captured_arguments in Hrest. rewrite Hrest. by eexists.
  Qed.
End Names.

Lemma captured_fragment {Name} i n (params : list Name) :
  forallb call_fragment (captured_arguments i n params) = true.
Proof.
  induction n as [|n IH] in i |- *; first by induction params.
  apply IH.
Qed.

Section Semantics.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).

  Lemma captured_values params xs start prefix mode w k fail :
    supplied locals params xs -> drop start (constants table) = prefix ->
    (evaluate_all (evaluate api table locals mode)
        (captured_arguments start (length prefix) params) w k fail <->
      k (ObjectValue <$> (prefix ++ xs)) w).
  Proof.
    intros Hxs. induction prefix as [|x rest IH] in start,k |- *; intros Hdrop.
    - by apply positional_arguments.
    - have Hx : constants table !! start = Some x.
      { have Hfirst : drop start (constants table) !! 0 = Some x by rewrite Hdrop.
        by rewrite lookup_drop Nat.add_0_r in Hfirst. }
      rewrite (drop_S _ _ _ Hx) in Hdrop. injection Hdrop as Hrest.
      cbn [captured_arguments length seq fmap list_fmap app evaluate_all evaluate followed].
      rewrite Hx. cbn [fmap option_fmap option_effect]. rewrite observe_success.
      by apply (IH (S start)).
  Qed.
End Semantics.
