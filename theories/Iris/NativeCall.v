From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Interop.
From SnakeEyes.Iris Require Import Contract Effects Methods Argument Bind CFunctions
  ObjectCall Adoption Capture Interop.

(* Marshal one already evaluated argument. The binding must expose an
   actual handle with its loan before entering the body. The selected
   implementation decides how the self parameter is represented. *)
Section Argument.
  Context {Σ : gFunctors} {Id H : Type}.
  Variable argument : H -> Id -> iProp Σ.

  Definition lend_one : binding Σ (Id * list Id) H.
  Proof.
    refine {| run := λ a Φ, match a.2 with
      | [x] => (∃ p, argument p x ∗ (argument p x -∗ Φ p))%I
      | _ => False%I
      end |}.
    iIntros ([f [|x [|y xs]]] Φ Ψ) "H Hk"; try done.
    iDestruct "H" as (p) "[Hp H]". iExists p. iFrame.
    iIntros "Hp". by iApply ("Hk" with "(H Hp)").
  Defined.
End Argument.

Section One.
  Context {Σ : gFunctors} {W Id E Frame Native H V Self : Type}.
  Variable m : call_semantics W Id E Frame Native.
  Variable runtime : W -> option E -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable owns argument : H -> Id -> iProp Σ.
  Variable self : Self.
  Variable body : binding Σ (Self * H) V.
  Local Notation hold := (held denotes owns).

  Definition native_one :=
    dispatch (λ a, invoke (lend_one argument) a (λ p,
      invoke (capture runtime denotes owns body) (self,p) finish)).

  (* Reading a method definition and checking its convention is a
     separate obligation at resolution. No cast from an arbitrary
     function address to this signature is licensed by the rule. *)
  Theorem from_callback (valid : W -> option Id -> Self -> Prop)
      (implementation : option Id -> Id -> effect W Id E) k bound :
    (forall x, hold x ⊣⊢ ∃ p, argument p x) ->
    (forall f xs w, resolve m f xs w = NativeEntry k -> valid w bound self) ->
    unary_entry m (NativeEntry k) (implementation bound) ->
    one_arg_spec runtime argument valid implementation (owned_binding denotes owns body) -∗
    body_spec m runtime hold (NativeEntry k) native_one.
  Proof.
    iIntros (Hhold Hself Hentry) "#Hcallback".
    iIntros "!>" (f xs w Hk) "Hf Hargs Hw".
    destruct (Hentry _ _ _ Hk) as (x & Hxs & Haction). subst xs.
    iEval (rewrite /positional_refs big_sepL_singleton Hhold) in "Hargs". iDestruct "Hargs" as (p) "Hp".
    iExists p. iFrame "Hp". iIntros "Hp".
    iPoseProof ("Hcallback" $! self p bound x w with "[%] Hp Hw") as "Hcall".
    { by eapply Hself. }
    iPoseProof (run_capture with "Hcall") as "Hcall".
    iApply (run_wand with "Hcall"). iIntros (out) "Hr".
    iDestruct "Hr" as (after Hstep) "[[Hp Hout] Hw]".
    iExists after. iFrame "Hf Hw Hout". iSplit.
    - iPureIntro. by apply Haction.
    - rewrite /positional_refs big_sepL_singleton Hhold. by iExists p.
  Qed.
End One.
