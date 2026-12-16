From Stdlib Require Import ssreflect.
From stdpp Require Import list countable.
From SnakeEyes.Runtime Require Import Result Effects ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import ContextScope.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine StatementSlots WithTail
  Statements StatementCheck StatementRaise StatementAssign StatementTyping StatementProjection
  CatchDecision CatchJobs CatchSlot CatchProjection NestedCatch NestedCatchRuns NestedCatchWP.

(* Structural induction follows a concrete execution prefix twice.
   Projecting it determines which abstract service proof can be
   reused after each callback, exception or change of local slots. *)
Section Projection.
  Context `{EqDecision Name} {V W PublicSlot PrivateSlot : Type} `{Countable Id}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable steady : V -> V -> Prop.
  Variable high : handler_stack Id -> expression_runtime W Id.
  Variable low : handler_stack Id -> expression_runtime V Id.
  Variable model : handler_stack Id -> context_model W Id PublicSlot Id.
  Variable actual : handler_stack Id -> context_model V Id PrivateSlot Id.
  Variable Hlink : scope_projection view valid steady high low model actual.
  Variable table : pools Id.
  Variable spec : inactive_service W Id.
  Variable impl : inactive_service V Id.
  Hypothesis Hmissing : projects_answer view valid spec impl.
  Variable public : handler_stack Id -> catch_policy W Id.
  Variable private_policy : handler_stack Id -> catch_policy V Id.
  Hypothesis Hdecision : ∀ s e x, projects_answer view valid
    (decide_catch (public s) e x) (decide_catch (private_policy s) e x).
  Local Notation project_body :=
    (project_statement_with _ _ _ _ _ _ _ Hlink table spec impl Hmissing).
  Local Notation project_guard := (projects_result _ _ _ _ _ _ _ Hlink table).
  Local Notation active s e := (push_frame (Some e) s).
  Local Notation hi := (suite_effect high model table spec public).
  Local Notation lo := (suite_effect low actual table impl private_policy).
  Local Notation hcases := (handler_effect high model table spec public).
  Local Notation lcases := (handler_effect low actual table impl private_policy).
  Local Notation preserve := (projects_answer view valid).
  Local Notation resources W := (handler_stack Id -> list Id -> list instruction -> W -> Prop)%type.
  Local Notation hneed h := (suite_needs high model table h spec public).
  Local Notation lneed l := (suite_needs low actual table l impl private_policy).
  Local Notation layout := (suite_layout low actual table impl private_policy).

  (* These hypotheses are required for service transfer only.
     Completion projection is independent of progress. *)
  Record suite_transfer (h : resources W) (l : resources V) := {
    lift_site : ∀ s xs ops v, valid v -> h s xs ops (view v) -> l s xs ops v;
    lift_leaf : ∀ s (names : list Name) stmt code xs v,
      length xs = length names -> check_statement table names stmt = Some code ->
      valid v -> statement_needs_with high model table h spec s names stmt code xs (view v) ->
      statement_needs_with low actual table l impl s names stmt code xs v;
    lift_match : ∀ t e x v, valid v ->
      match_ready (public t) e x (view v) -> match_ready (private_policy t) e x v
  }.

  Lemma project_local_arm slot (e : Id) (body : local_effect W Id Id Id)
      (body' : local_effect V Id Id Id) xs :
    preserve (body (arm_inputs slot e xs)) (body' (arm_inputs slot e xs)) ->
    preserve (arm_effect slot e body xs) (arm_effect slot e body' xs).
  Proof.
    destruct slot; last done. intros Hbody v r t Hv (inner & Hrun & ->).
    destruct (Hbody _ _ _ Hv Hrun) as [Hok Ht]. split; last done. by exists inner.
  Qed.

  Lemma nested_projection :
    (∀ (source : Suite.source Name) s names code xs,
      length xs = length names -> check_suite table names source = Some code ->
      preserve (hi s names source xs) (lo s names source xs) ∧
      ∀ h l, suite_transfer h l -> ∀ v, valid v ->
      hneed h s names source code xs (view v) -> lneed l s names source code xs v) ∧
    (∀ (cases : Suite.handlers Name) s names code xs e,
      length xs = length names -> check_handlers table names cases = Some code ->
      preserve (hcases (active s e) names e cases xs) (lcases (active s e) names e cases xs) ∧
      ∀ h l, suite_transfer h l -> ∀ v, valid v ->
      handler_needs high model table h spec public (active s e) names e cases code xs (view v) ->
      handler_needs low actual table l impl private_policy (active s e) names e cases code xs v).
  Proof.
    apply Suite.induction.
    - intros stmt s names code xs Hlen Hcheck.
      apply fmap_Some in Hcheck as (body & Hb & ->). split.
      + exact (project_body s names _ _ xs Hlen Hb).
      + intros h l Hl v Hv. exact (lift_leaf _ _ Hl s names _ _ xs v Hlen Hb Hv).
    - intros body Hb cases Hc s names code xs Hlen Hcheck.
      apply checked_try in Hcheck as (first & tail & -> & Hfirst & Htail).
      destruct (Hb s _ _ _ Hlen Hfirst) as [P L]. split.
      + intros v out t Hv (ys & r & u & Hbody & Hrun).
        destruct (P _ _ _ Hv Hbody) as [Hok Hu]. destruct r as [x|e].
        * destruct Hrun as [-> ->]. split; last done. by exists ys,(Returned x),(view u).
        * have He : length ys = length xs := layout s names body _ _ _ _ Hbody.
          destruct (proj1 (Hc s names tail ys e (eq_trans He Hlen) Htail)
            _ _ _ Hu Hrun) as [Hresult Ht].
          split; last done. by exists ys,(Raised e),(view u).
      + intros h l Hl v Hv [Hbody Hhandler]. split; first by apply (L _ _ Hl).
        intros ys e u Hwork. destruct (P _ _ _ Hv Hwork) as [Hstep Hu].
        have He : length ys = length xs := layout s names body _ _ _ _ Hwork.
        exact (proj2 (Hc s names tail ys e (eq_trans He Hlen) Htail)
          _ _ Hl u Hu (Hhandler _ _ _ Hstep)).
    - intros op name body Hb next Hn s names code xs Hlen Hcheck.
      apply checked_with in Hcheck as (header & inner & tail & -> & Hh & Hi & Htail).
      have Hopen := projects_opening _ _ _ _ _ _ _ Hlink table s _ _ _ xs Hlen Hh.
      have Hclose := projects_exit _ _ _ _ _ _ _ Hlink s.
      have Hslots x : length (x::xs) = length (name::names) by simpl; rewrite Hlen.
      split.
      + intros v out t Hv (setup & mid & Hop & Hrest).
        destruct (Hopen _ _ _ Hv Hop) as [Hentry Hmid].
        destruct setup as [[saved x]|e]; last first.
        { destruct Hrest as [-> ->]. split; last done. by exists (Raised e),(view mid). }
        destruct Hrest as (ys & reason & u & answer & z & current & Hwork & Hexit & Hnext & ->).
        destruct (proj1 (Hb s _ _ _ (Hslots x) Hi) _ _ _ Hmid Hwork) as [Hbody Hu].
        destruct (Hclose _ _ _ _ _ Hu Hexit) as [Hleave Hz].
        have Hrest : after_leave (hi s (name::names) next) ys answer
            (view z) current (view t) ∧ valid t.
        { destruct answer as [[a|]|e]; try by destruct Hnext as [-> ->].
          have He : length ys = length (x::xs) := layout s _ body _ _ _ _ Hwork.
          exact (proj1 (Hn s _ _ ys (eq_trans He (Hslots x)) Htail) _ _ _ Hz Hnext). }
        destruct Hrest as [Hcontinue Ht]. split; last done.
        exists (Returned (saved,x)),(view mid). split; first done.
        by exists ys,reason,(view u),answer,(view z),current.
      + intros h l Hl v Hv [Hhead Hsuite]. split; first exact (lift_site _ _ Hl _ _ _ v Hv Hhead).
        intros saved x mid Hop. destruct (Hopen _ _ _ Hv Hop) as [Henter Hmid].
        destruct (Hsuite _ _ _ Henter) as [Hbody Htail'].
        destruct (Hb s _ _ _ (Hslots x) Hi) as [P L]. split; first by apply (L _ _ Hl).
        intros ys reason u t Hwork Hleave.
        destruct (P _ _ _ Hmid Hwork) as [Hr Hu].
        destruct (Hclose _ _ _ _ _ Hu Hleave) as [Hout Ht].
        have He : length ys = length (x::xs) := layout s _ body _ _ _ _ Hwork.
        exact (proj2 (Hn s _ _ ys (eq_trans He (Hslots x)) Htail)
          _ _ Hl t Ht (Htail' _ _ _ _ Hr Hout)).
    - intros mode body Hb cleanup Hc s names code xs Hlen Hcheck.
      apply checked_finally in Hcheck as (first & tail & -> & Hfirst & Htail).
      destruct (Hb s _ _ _ Hlen Hfirst) as [P L]. split.
      + intros v out t Hv (ys & prior & u & current & Hwork & Hlast & ->).
        destruct (P _ _ _ Hv Hwork) as [Hbody Hu].
        have He : length ys = length xs := layout s _ body _ _ _ _ Hwork.
        destruct (proj1 (Hc (exit_stack s prior) _ _ _ (eq_trans He Hlen) Htail)
          _ _ _ Hu Hlast) as [Hcleanup Ht].
        split; last done. by exists ys,prior,(view u),current.
      + intros h l Hl v Hv [Hbody Hcleanup]. split; first by apply (L _ _ Hl).
        intros ys prior u Hwork. destruct (P _ _ _ Hv Hwork) as [Hstep Hu].
        have He : length ys = length xs := layout s _ body _ _ _ _ Hwork.
        exact (proj2 (Hc (exit_stack s prior) _ _ _ (eq_trans He Hlen) Htail)
          _ _ Hl u Hu (Hcleanup _ _ _ Hstep)).
    - intros rhs dest next Hn s names code xs Hlen Hcheck.
      apply checked_eval in Hcheck as (ops & tail & -> & Hrhs & Htail).
      have Hexpr := project_guard s names _ _ xs Hlen Hrhs.
      have Hstep x := Hn s _ _ _ (LocalStore.length_after dest names x xs Hlen) Htail.
      split.
      + intros v out t Hv ([x|e] & u & Hrun & Hnext);
          destruct (Hexpr _ _ _ Hv Hrun) as [Hok Hu].
        * destruct Hnext as (current & Hwork & ->).
          destruct (proj1 (Hstep x) _ _ _ Hu Hwork) as [Hbody Ht].
          split; last done. exists (Returned x),(view u). split; first done. by exists current.
        * destruct Hnext as [-> ->]. split; last done. by exists (Raised e),(view u).
      + intros h l Hl v Hv [Hhead Hnext]. split; first exact (lift_site _ _ Hl _ _ _ v Hv Hhead).
        intros x u Hrun. destruct (Hexpr _ _ _ Hv Hrun) as [Hok Hu].
        exact (proj2 (Hstep x) _ _ Hl _ Hu (Hnext _ _ Hok)).
    - intros guard target body Hb rest Hr s names code xs e Hlen Hcheck.
      apply checked_guard in Hcheck as (ops & inside & tail & -> & _ & Hg & Hi & Htail).
      have Htest := project_catch_test _ _ _ _ _ _ _ Hlink table public private_policy
        Hdecision s names e guard ops xs Hlen Hg.
      destruct (Hb (active s e) _ _ _ (arm_length target names e xs Hlen) Hi) as [P L].
      destruct (Hr s names tail xs e Hlen Htail) as [P' L']. split.
      + intros v out t Hv (a & u & Hprobe & Hrun).
        destruct (Htest _ _ _ Hv Hprobe) as [Hok Hu]. destruct a as [[|]|z].
        * destruct (project_local_arm _ _ _ _ _ P _ _ _ Hu Hrun) as [Hy Ht].
          split; last done. by exists (Returned true),(view u).
        * destruct (P' _ _ _ Hu Hrun) as [Hn Ht].
          split; last done. by exists (Returned false),(view u).
        * destruct Hrun as [-> ->]. split; last done. by exists (Raised z),(view u).
      + intros h l Hl v Hv (Hexpr & Hready & Hyes & Hno).
        split; first exact (lift_site _ _ Hl _ _ _ v Hv Hexpr). split.
        * intros x u Htarget.
          destruct (project_guard (active s e) names _ _ xs Hlen Hg _ _ _ Hv Htarget) as [Hok Hu].
          exact (lift_match _ _ Hl _ _ _ _ Hu (Hready _ _ Hok)).
        * split; intros u Hrun; destruct (Htest _ _ _ Hv Hrun) as [Hok Hu].
          -- exact (L _ _ Hl _ Hu (Hyes _ Hok)).
          -- exact (L' _ _ Hl _ Hu (Hno _ Hok)).
    - intros body Hb s names code xs e Hlen Hcheck.
      apply fmap_Some in Hcheck as (first & Hfirst & ->). by apply Hb.
    - intros s names code xs e _ [= <-]. split; last done.
      intros v out t Hv Hrun.
      apply (raise_same _ (active s e) _ _ e _ _ eq_refl) in Hrun as [-> ->].
      split; last done. by apply (raise_same _ (active s e) _ _ e _ _ eq_refl).
  Qed.

  Theorem project_suite s (names : list Name) source code xs :
    lower_suite table names (length xs) source = Some code ->
    preserve (hi s names source xs) (lo s names source xs).
  Proof.
    intros Hcheck. apply lower_suite_valid in Hcheck as (_ & Hlen & Hcheck).
    exact (proj1 (proj1 nested_projection source s names code xs Hlen Hcheck)).
  Qed.
End Projection.
