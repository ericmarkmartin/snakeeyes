From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods CallFrame.
From SnakeEyes.CAPI Require Import Reference.
From SnakeEyes.CPython Require Import ReserveFields MakeTpCallInvoke MakeTpCallTuple
  MethodDispatch MethodLookupFrame SlotTpCallFrame SlotTpCallModel SlotTpLookup
  SlotTpCallService SlotTpCallApi.
From SnakeEyes.Palladium Require Import PresenceGraph PresenceFailure PresenceReroute
  PresenceCallName.
From SnakeEyes.Examples.CFunctions Require Import PresenceName PresenceSlot.

Module SlotName.
  Import Watched FailedRead.
  Local Open Scope nat_scope.

  Definition canonical (v : val) :=
    val_to_loc v = Some NULL_loc -> v = val_of_loc NULL_loc.

  Section Slot.
    Context `{!refinedcG Σ}.
    Variable how : CallName.route.
    Variable why : fault.
    Variable nested : world -> option nat -> iProp Σ.
    Variable receiver owned : loc -> nat -> iProp Σ.
    Variable target : loc -> method_target nat -> iProp Σ.
    Variable kind : world -> nat -> loc.
    Variable e : st_symbols.
    Variable g : required_symbols.
    Variable thread : loc.
    Variable share : Qp.
    Local Notation rt := (st_runtime e).
    Local Notation methods := (CallName.methods how why).
    Local Notation invoke := (positional_frame methods).

    Definition packed a k (args : list nat) :=
      (⌜a = empty_tuple rt ∧ k = NULL_loc ∧ args = []⌝ ∗ mt_empty rt share)%I.

    (* Direct receives the name as self. Bound receives no arguments,
       and no invocation proof at all is needed on a failed getter. *)
    Definition chosen q :=
      match CallName.prepared how why with
      | Returned plan => (∀ m,
          st_invocation invoke nested receiver owned target packed canonical e thread
            q 14 m plan (empty_tuple rt) NULL_loc [] initial)%I
      | Raised _ => emp%I
      end.

    Lemma ready q :
      chosen q -∗
      st_reachable methods invoke nested receiver owned target packed canonical e thread
        q 14 (empty_tuple rt) NULL_loc [] initial.
    Proof.
      iIntros "Hcall" (m plan mid Hlookup).
      have Hfind : find_special (method_attrs methods) call_name initial 14 = Some 36 by done.
      rewrite /lookup_step Hfind in Hlookup.
      destruct Hlookup as (first & [= <-] & Hprepare).
      apply (proj1 (CallName.prepare_call how why _ _)) in Hprepare as [Hplan ->].
      rewrite /chosen. destruct how; simpl in Hplan; inversion Hplan; subst plan;
        cbn [CallName.prepared CallName.before_call]; by iApply ("Hcall" $! m).
    Qed.

    Definition services ml tls desc locate q :=
      st_actions_with methods CallName.missing nested receiver target kind e g thread
        (chosen q) ml tls desc locate.

    (* Transfer the concrete header loans into the receiver at entry.
       No class layout is requested back after the reentrant call. *)
    Theorem through ml tls current desc locate p q t relay cls flags fn :
      st_code e g (fn_loc fn) ml tls current -∗ services ml tls desc locate q -∗
      (PresenceName.header p q t relay cls flags -∗ PresenceSlot.field cls fn -∗
        receiver q 14) -∗
      PresenceSlot.invoke nested rt p q t relay cls flags fn share
        initial (error why) changed.
    Proof.
      iIntros "Hcode (Htls & Hindicator & Hsearch & Hdesc & Hmiss & Hlive & Hcall & Hdrop)
        Hloan Hheader Hfield Hcount Hw".
      iPoseProof ("Hloan" with "Hheader Hfield") as "Hq".
      iPoseProof (ready with "Hcall") as "Hreach".
      iPoseProof (wp_slot_method_at methods invoke CallName.missing nested receiver owned target
        packed canonical kind e g thread (fn_loc fn) ml tls current desc locate
        q 14 (empty_tuple rt) NULL_loc [] initial ltac:(done)
        with "Hcode [Htls Hindicator Hsearch Hdesc Hmiss Hlive Hreach Hdrop] Hq [Hcount] Hw")
        as "Hslot".
      { iFrame. }
      { iFrame. done. }
      iApply (wp_wand with "Hslot").
      iIntros (v) "(_ & [_ Hcount] & %Hcanonical & Hpost)".
      iDestruct "Hpost" as (out after Hstep) "Hnew".
      apply (proj1 (CallName.from_initial how why out after)) in Hstep as [-> ->].
      iDestruct "Hnew" as "[%Hv Hw]". iFrame. by iPureIntro; apply Hcanonical.
    Qed.
  End Slot.
End SlotName.
