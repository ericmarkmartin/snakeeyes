From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Interop.
From SnakeEyes.Iris Require Import Contract Effects Methods ItemCalls Interop.

(* A dispatcher may select an implementation with a narrower input
   domain than the source call. It must establish the arity and the
   precondition in the world where the call actually starts. *)
Module PairEntry.
  Section Pair.
    Context {Σ : gFunctors} {W Id E H : Type}.
    Variable encode : Id -> H.
    Variable implementation : binding Σ (H * H) (api_result Id E).

    Definition entry : binding Σ (Id * list Id) (api_result Id E).
    Proof.
      refine {| run := λ arg Φ, match arg.2 with
        | [x;y] => run implementation (encode x,encode y) Φ
        | _ => False%I
        end |}.
      iIntros ([f [|x [|y [|z zs]]]] Φ Ψ) "H Hk"; try by iExFalso.
      by iApply (run_wand with "H Hk").
    Defined.

    Variable runtime : W -> option E -> iProp Σ.
    Variable receive : H -> Id -> iProp Σ.
    Variable own hold : Id -> iProp Σ.
    Variable pre : W -> Id -> Id -> Prop.
    Variable action : Id -> Id -> effect W Id E.

    Definition checked :=
      (□ ∀ x y w, ⌜pre w x y⌝ -∗
        receive (encode x) x -∗ receive (encode y) y -∗ runtime w None -∗
        run_effect runtime implementation (encode x,encode y) (action x y) w
          (λ out _, receive (encode x) x ∗ receive (encode y) y ∗ success_refs own out))%I.

    Context {Frame Native : Type}.
    Variable calls : call_semantics W Id E Frame Native.
    Variable tag : destination Frame Native.

    Definition routed :=
      ∀ f raw w, resolve calls f raw w = tag ->
        ∃ x y, raw = [x;y] ∧ pre w x y ∧
          ∀ out t, action x y w out t -> enter calls tag f [x;y] w out t.

    (* Each occurrence has its own loan. The saved callable, both
       operands and any returned result can refer to the same object. *)
    Theorem selected :
      routed ->
      (∀ x, hold x -∗ receive (encode x) x ∗ (receive (encode x) x -∗ hold x)) ->
      (∀ x, own x -∗ hold x) ->
      checked -∗ body_spec calls runtime hold tag entry.
    Proof.
      intros Hroute Hloan Hreturn. iIntros "#H !>" (f raw w Htag) "Hf Hargs Hw".
      destruct (Hroute _ _ _ Htag) as (x & y & -> & Hpre & Hstep).
      iEval (rewrite /positional_refs !big_sepL_cons big_sepL_nil) in "Hargs".
      iDestruct "Hargs" as "(Hx & Hy & _)".
      iDestruct (Hloan with "Hx") as "[Hx Hrx]".
      iDestruct (Hloan with "Hy") as "[Hy Hry]".
      iApply (run_wand implementation with "(H [] Hx Hy Hw)"); first done.
      iIntros (out) "Hr". iDestruct "Hr" as (t Hr) "((Hx & Hy & Ho) & Hw)".
      iExists t. iSplit; first by iPureIntro; apply Hstep.
      iDestruct ("Hrx" with "Hx") as "Hx". iDestruct ("Hry" with "Hy") as "Hy".
      rewrite /positional_refs !big_sepL_cons big_sepL_nil. iFrame.
      destruct out; last done. by iApply Hreturn.
    Qed.
  End Pair.
End PairEntry.
