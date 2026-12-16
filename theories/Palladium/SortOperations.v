From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects Result Effects CodeNames Length Integral Boxing.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Expression ExpressionEffects ExpressionMachine
  ExpressionOwnership ExpressionBoundary FrameControl FrameOperands FrameBoxing SortServices.

Section Operations.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable roots : root_policy Σ W Id.
  Local Notation check := (services api table inputs γ heap roots).

  Lemma services_local policy stack i code w v :
    inputs !! i = Some v ->
    check policy (v::stack) code w ->
    check policy stack (ReadLocal i :: code) w.
  Proof.
    intros Hi Hrest. split; first done. intros u after Hrun.
    change (option_effect (E:=Id) (inputs !! i) w (Returned u) after) in Hrun.
    rewrite Hi in Hrun. by destruct Hrun as [[= ->] ->].
  Qed.

  Lemma services_constant policy stack i code w x :
    constants table !! i = Some x ->
    check policy (ObjectValue x::stack) code w ->
    check policy stack (LoadConstant i :: code) w.
  Proof.
    intros Hi Hrest. split; first done. intros u after Hrun.
    change (option_effect (E:=Id) (ObjectValue <$> constants table !! i)
      w (Returned u) after) in Hrun.
    rewrite Hi in Hrun. by destruct Hrun as [[= ->] ->].
  Qed.

  Lemma services_name policy stack i code w x :
    name_ids (name_literals table) !! i = Some x ->
    check policy (ObjectValue x::stack) code w ->
    check policy stack (LoadNameLiteral i :: code) w.
  Proof.
    intros Hi Hrest. split; first done. intros u after Hrun.
    change (option_effect (E:=Id) (ObjectValue <$> name_ids (name_literals table) !! i)
      w (Returned u) after) in Hrun.
    rewrite Hi in Hrun. by destruct Hrun as [[= ->] ->].
  Qed.

  (* A shared call uses its public effect to expose the obligations
     of the remaining code, after any nested mutations. The linker
     supplies the ownership transfer for the invocation itself. *)
  Lemma services_request f xs stack code w :
    (∀ x after, call_object api f xs w (Returned x) after ->
      check SharedCalls (ObjectValue x::stack) code after) ->
    check SharedCalls (request_operands f xs stack) (InvokeObject (length xs)::code) w.
  Proof.
    intros Hrest. split; first done. intros v after Hrun.
    rewrite request_effect operands_decoded lift_value_exact in Hrun.
    destruct Hrun as ([x|e] & Hcall & Htag); last done. injection Htag as ->.
    have Hlen : arity (InvokeObject (length xs)) = length (ObjectValue <$> (f :: xs))
      by rewrite length_fmap.
    rewrite /request_operands (proj2 (instruction_inputs api table inputs _ _ stack Hlen)).
    by apply Hrest.
  Qed.
End Operations.

Section Numeric.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id)}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable policy : call_policy.
  Local Notation check := (services api table inputs γ heap (private_roots extra) policy).
  Local Notation held := (active_roots table inputs).
  Local Notation scalar := (length_value (scalar_bound api)).
  Local Notation tag := (λ n : scalar, ScalarValue (Id:=Id) (length_Z n)).

  Lemma services_length stack code w x :
    scalar_contract γ heap extra api ->
    (∀ n after, raw_length api x w (Returned n) after ->
      check (tag n::stack) code after) ->
    check (ObjectValue x::stack) (MeasureLength::code) w.
  Proof.
    intros Hsize Hrest. split.
    - intros _. exact (scalar_support γ heap extra api x (held stack) w Hsize).
    - intros v after Hrun. apply lift_value_exact in Hrun as ([n|e] & Hsize' & Htag); last done.
      injection Htag as ->. by apply Hrest.
  Qed.

  Variable ints : integral_model W Id Id.

  (* The checked shape permits any scalar. Knowing that it came from
     a bounded length enables reuse of the narrower boxing contract. *)
  Lemma services_box_length stack code w n :
    wrap_integer api = box_integer ints ->
    constructor_contract γ heap extra api ints ->
    (∀ y after, box_length ints n w (Returned y) after ->
      check (ObjectValue y::stack) code after) ->
    check (tag n::stack) (MakeInteger::code) w.
  Proof.
    intros Hwrap Hmake Hrest. split.
    - intros _. exact (constructor_support γ heap extra api ints n (held stack) w Hwrap Hmake).
    - intros v after Hrun.
      change (wrap_effect api (tag n) w (Returned v) after) in Hrun.
      rewrite /wrap_effect Hwrap in Hrun.
      apply lift_value_exact in Hrun as ([y|e] & Hm & Htag); last done.
      injection Htag as ->. by apply Hrest.
  Qed.

  Lemma services_boxed stack code w x :
    scalar_contract γ heap extra api ->
    wrap_integer api = box_integer ints ->
    constructor_contract γ heap extra api ints ->
    (∀ y after, boxed_size ints (raw_length api) x w (Returned y) after ->
      check (ObjectValue y::stack) code after) ->
    check (ObjectValue x::stack) (MeasureLength::MakeInteger::code) w.
  Proof.
    intros Hsize Hwrap Hmake Hrest. apply services_length; first done. intros n mid Hn.
    apply services_box_length; [done|done|]. intros y after Hm.
    apply Hrest. by exists (Returned n), mid.
  Qed.
End Numeric.
