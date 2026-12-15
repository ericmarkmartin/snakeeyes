From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed BuildValue BuildDrain BuildGroup
  BuildSequence BuildPlan BuildUnits BuildTrace.
From SnakeEyes.CAPI Require Import Reference CString BuildInput BuildConverter BuildPlan.
From SnakeEyes.Examples.BuildGroups Require Import Code Proof.
Local Open Scope list_scope.

(* Number the successful capsules by the positive code written by
   inspect.c. Their destruction writes the corresponding negative code.
   The error objects themselves have an external owner. *)
Section Callbacks.
  Context `{!refinedcG Σ} {W E : Type}.
  Variable m : model W Z E.
  Variable log : W -> list Z.
  Local Notation task := (effect W Z E).
  Local Notation result := (api_result Z E).
  Local Notation event := (result * list Z)%type.
  Local Notation core := (BuildUnits.objects m).
  Local Notation replace := (replace_error m).
  Local Notation drop := (λ (x : Z) (_ : E), [-x]).
  Local Notation quiet := (λ _ _ : E, @nil Z).
  Local Notation prediction := (BuildTrace.failure drop quiet []).
  Variable watch : observer log drop quiet core replace.

  Record hook := Hook {
    code : loc;
    data : loc;
    body : task;
    back : iProp Σ
  }.
  Variable a b c d : hook.

  Definition unit_of h : input Σ W Z E := Convert OCode (code h) (data h) (body h) (back h).
  Definition nested :=
    Block ListGroup (Arg (unit_of a)
      (Block TupleGroup (Arg (unit_of b) (Arg (unit_of c) EndPlan))
        (Arg (unit_of d) EndPlan))) EndPlan.
  Definition inner :=
    group core replace (storage core TuplePayload) [body b;body c].
  Definition trace (primary : E) (events : list Z) :=
    records log (build m nested) (Raised primary,events).

  Hypothesis Hfirst : records log (body a) (Returned 1,[1]).
  Hypothesis Hlast : records log (body d) (Returned 4,[4]).

  Lemma combine (second third : result) e inside events :
    records log (body b) (second,[2]) -> records log (body c) (third,[3]) ->
    prediction [(second,[2]);(third,[3])] = Some (e,inside) ->
    prediction [(Returned 1,[1]);(Raised e,inside);(Returned 4,[4])] = Some (e,events) ->
    trace e events.
  Proof.
    intros Hb Hc Hin Hout.
    have Hinner : records log inner (Raised e,inside).
    { apply (predict log drop quiet core replace watch TuplePayload [body b;body c]
        [(second,[2]);(third,[3])]); last done.
      constructor; first exact Hb. constructor; first exact Hc. constructor. }
    apply (predict log drop quiet core replace watch ListPayload [body a;inner;body d]
      [(Returned 1,[1]);(Raised e,inside);(Returned 4,[4])]); last done.
    constructor; first exact Hfirst. constructor; first exact Hinner.
    constructor; first exact Hlast. constructor.
  Qed.

  Lemma third_fails e :
    records log (body b) (Returned 2,[2]) -> records log (body c) (Raised e,[3]) ->
    trace e [1;2;3;-2;4;-4;-1].
  Proof. intros Hb Hc. by apply (combine _ _ _ [2;3;-2] _ Hb Hc). Qed.

  Lemma second_fails e :
    records log (body b) (Raised e,[2]) -> records log (body c) (Returned 3,[3]) ->
    trace e [1;2;3;-3;4;-4;-1].
  Proof. intros Hb Hc. by apply (combine _ _ _ [2;3;-3] _ Hb Hc). Qed.

  Lemma both_fail e other :
    records log (body b) (Raised e,[2]) -> records log (body c) (Raised other,[3]) ->
    trace e [1;2;3;4;-4;-1].
  Proof. intros Hb Hc. by apply (combine _ _ _ [2;3] _ Hb Hc). Qed.

  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Z -> iProp Σ.

  Definition spelling := [91;79;38;40;79;38;79;38;41;79;38;93].
  Definition values := val_of_loc <$>
    [code a;data a;code b;data b;code c;data c;code d;data d].
  Definition ready h := converter runtime owned (code h) (data h) (body h) (back h).

  (* Every callback returns its own resources, even the callback run
     after the failure of the inner group. *)
  Theorem wp_trace client entry f w e events :
    trace e events ->
    fntbl_entry client (impl_client_callbacks entry) -∗
    api m runtime receiver owned converters entry -∗
    cstring_fraction f.1 f.2 spelling -∗ ready a -∗ ready b -∗ ready c -∗ ready d -∗
    runtime w None -∗
    WP build_call client (f,values) {{ v,
      cstring_fraction f.1 f.2 spelling ∗ back a ∗ back b ∗ back c ∗ back d ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗
      ∃ after, ⌜log after = log w ++ events⌝ ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Ht) "Hfn Hapi Hf Ha Hb Hc Hd Hw".
    iPoseProof (wp_callbacks m runtime receiver owned with "Hfn Hapi") as "Hclient".
    iPoseProof (wp_build m runtime receiver owned converters client f values nested w
      with "Hclient [Hf] [Ha Hb Hc Hd] Hw") as "H".
    - done.
    - do 8 (constructor; first done). constructor.
    - iSplit; first done. iExact "Hf".
    - rewrite /before /nested /=. by iFrame.
    - iApply (wp_wand with "H"). iIntros (v) "([_ Hf] & Hback & H)".
      iEval (rewrite /after /nested /=) in "Hback".
      iDestruct "Hback" as "(Ha & Hb & Hc & Hd & _)".
      iDestruct "H" as (out after Hrun) "H".
      destruct (Ht _ _ _ Hrun) as [-> Hlog]. iDestruct "H" as "[Hv Hw]".
      by iFrame.
  Qed.
End Callbacks.
