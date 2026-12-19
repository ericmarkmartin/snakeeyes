From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text Constants Lookup
  BuiltinHasattr Interop.
From SnakeEyes.Iris Require Import Contract Effects Methods ItemCalls Interop.
From SnakeEyes.CAPI Require Import Lookup Constants.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame PairFrame GuardedPair
  GetterHeap PresenceGraph PresenceLookup PresenceProgram PresenceResults.
From SnakeEyes.Examples.Lookup Require Import Code.
From SnakeEyes.Examples.Constants Require Import Code.
From SnakeEyes.Examples.CFunctions Require Import PresenceClients PresenceInstall.

Local Open Scope nat_scope.

Module PresenceCall.
  Import Watched FieldTest WatchCall.
  Inductive path := Hit | Miss | BadKey | Rebound.
  Definition name p := match p with Hit | Rebound => 6 | Miss => 12 | BadKey => 2 end.
  Definition target p := match p with Rebound => 10 | _ => 3 end.
  Definition reply p : api_result nat nat :=
    match p with Hit => Returned 26 | Miss => Returned 27
               | BadKey => Raised 7 | Rebound => Returned 14 end.
  Definition final p pinned :=
    match p with Hit => Snapshot (stage_after pinned) []
               | Rebound => Snapshot Detached [] | _ => initial end.
  Definition frame := PairFrame.body 25.
  Definition inputs p pinned := [name p;target p;keep pinned;2].
  Local Notation route := (GuardedPair.choose strings is_check).

  (* A non-string key and a legitimate use of getattr are both
     sent to the ordinary runtime. A miss with a valid key uses
     the C presence service and requests a False reference. *)
  Lemma selection p :
    route (target p) [2;name p] initial =
      match p with Hit | Miss => NativeEntry tt | _ => OtherEntry end.
  Proof. by destruct p. Qed.

  Lemma result_at p pinned :
    effect_at (frame_execution frame (api pinned) (inputs p pinned))
      initial (reply p) (final p pinned).
  Proof.
    intros r t. rewrite PairFrame.result.
    destruct p.
    - apply (test_at CheckPresence pinned).
    - apply (proj1 (missing_or_invalid pinned)).
    - apply (proj2 (missing_or_invalid pinned)).
    - apply (test_at ReadAttribute pinned).
  Qed.

  Section Bridge.
    Context `{!refinedcG Σ}.
    Variable pinned : bool.
    Variable runtime : world -> option nat -> iProp Σ.
    Variable receiver owned : loc -> nat -> iProp Σ.
    Variable live : world -> nat -> Prop.
    Variable address : world -> nat -> loc.
    Variable root : nat -> iProp Σ.
    Variable encode : nat -> loc.
    Variable fallback : binding Σ (nat * list nat) (api_result nat nat).
    Local Notation valid := (GuardedPair.unicode strings).
    Local Notation guard := (GuardedPair.cached strings is_check initial).
    Definition implementation :=
      PresenceInstall.optimized constants encode guard fallback.

    (* A proof of the binding's postcondition uses exactly the
       corresponding return or exception of this checked frame.
       Runtime C services, handle loans and the fallback stay open. *)
    Theorem execute check get check_api get_api p :
      (∀ x, root x -∗ receiver (encode x) x ∗ (receiver (encode x) x -∗ root x)) ->
      (∀ ptr x, owned ptr x -∗ root x) ->
      GuardedPair.on_miss strings is_check (api pinned) runtime root fallback -∗
      fntbl_entry check (impl_client_has_attr_checked check_api) -∗
      presence_spec (model pinned) runtime receiver valid Attribute Propagate check_api -∗
      fntbl_entry get (impl_client_constant get_api) -∗
      constant_spec constants runtime owned live address StrongConstant get_api -∗
      root 25 -∗ positional_refs root (inputs p pinned) -∗ runtime initial None -∗
      run (implementation check get) (target p,[2;name p]) (λ out,
        ⌜out = reply p ∧ frame_execution frame (api pinned) (inputs p pinned)
          initial out (final p pinned)⌝ ∗
        root 25 ∗ positional_refs root (inputs p pinned) ∗ success_refs root out ∗
        runtime (final p pinned) (pending out)).
    Proof.
      iIntros (Hloan Hown) "#Hmiss #Hcheck #Hp #Hget #Hc Hcode Hargs Hw".
      iPoseProof (PresenceInstall.execute strings is_check (api pinned) constants
        (model pinned) runtime receiver owned live address root encode guard fallback
        check get check_api get_api 25 (name p) (target p) (keep pinned) 2 initial
        (check_evidence pinned) Hloan Hown with "[] Hmiss Hcheck Hp Hget Hc Hcode Hargs Hw")
        as "H".
      { iApply GuardedPair.cached_guard. by intros. }
      iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (t Hrun) "((Hcode & Hargs & Hret) & Hw)".
      have [Hr Ht] := proj1 (result_at p pinned out t) Hrun. subst t.
      iFrame. by iPureIntro.
    Qed.
  End Bridge.
End PresenceCall.
