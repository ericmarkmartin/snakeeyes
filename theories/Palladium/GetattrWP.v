From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.Iris Require Import Contract Effects Methods OperatorPhase Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding StackWP StackNative
  ParticipantSum MemberWP GetattrService GetattrRuns GetattrResume.

Section Operations.
  Context {Σ : gFunctors} {W Id E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.

  Lemma getattr_inputs raw x n d :
    AttrService.unpack raw = Some (x,n,d) ->
    positional_refs hold raw ⊣⊢ positional_refs hold [x;n] ∗ accepted_ref hold d.
  Proof.
    destruct raw as [|a [|b [|c [|y rest]]]]; try discriminate;
      intros [= <- <- <-]; rewrite /positional_refs /accepted_ref !big_sepL_cons !big_sepL_nil;
      by rewrite !bi.sep_emp ?bi.sep_assoc.
  Qed.

  Definition borrow_reader (reader : W -> Id) :=
    (□ ∀ w, runtime w None ==∗ hold (reader w) ∗ runtime w None ∗
      (∀ t err, hold (reader w) -∗ runtime t err ==∗ runtime t err))%I.

  Definition wrong_count (arity : list Id -> W -> E -> W -> Prop) :=
    (□ ∀ raw w, ⌜AttrService.unpack raw = None⌝ -∗ runtime w None -∗
      ⌜∃ e t, arity raw w e t⌝ ∗
      ∀ e t, ⌜arity raw w e t⌝ ==∗ runtime t (Some e))%I.
End Operations.

Section Adapter.
  Context {W Id E Frame Native C K : Type}
    `{!invGS Σ, !ghost_varG Σ (machine_state W E)}.
  Variable reader : W -> Id.
  Variable missing : E -> bool.
  Variable clear : E -> W -> W -> Prop.
  Variable arity : list Id -> W -> E -> W -> Prop.
  Variable p : procedures W Id E Frame Native C K.
  Local Notation service := (AttrService.service reader missing clear arity).
  Variable member : participant_embedding service (program_part p).
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable δ : gname.
  Local Notation m := (stack_semantics p).
  Local Notation shared := (physical δ runtime).
  Local Notation target := (member_label member tt).
  Local Notation advance := (wp_member_step p member δ).
  Local Notation slot := (member_slot member).
  Local Notation code := (member_code member).
  Local Notation move := (AttrService.step reader missing clear arity).

  (* The default remains a loan from the caller. An unmatched error
     returns its pending root unchanged, including when the exception
     identity is also a receiver, argument or callable. *)
  Theorem getattr_body :
    borrow_reader runtime hold reader -∗ wrong_count runtime arity -∗
    clear_matched missing clear runtime -∗ copy_reference runtime hold -∗
    call_spec m shared hold (stack_call p δ) -∗
    body_spec m shared hold target (stack_body p δ target).
  Proof.
    have start f raw : begin_body p target f raw = code (AttrService.Enter raw)
      by exact (member_start member tt f raw).
    iIntros "#Hborrow #Hwrong #Hclear #Hcopy #Hcalls !>" (f raw w Hsel) "Hf Hraw [Ht Hw]".
    iIntros (ks Φ) "Hreturn". rewrite start.
    destruct (AttrService.unpack raw) as [[[x n] d]|] eqn:Hargs.
    - iApply (advance (AttrService.Enter raw) ks (w,None) with "Ht").
      { do 2 eexists. by eapply AttrService.Begin. }
      iIntros (act u Hmove) "Ht".
      change (move (AttrService.Enter raw) (w,None) act u) in Hmove.
      inversion Hmove as [xs a y k saved Hinput| | |]; subst; last congruence.
      rewrite Hargs in Hinput. injection Hinput as <- <- <-.
      iMod ("Hborrow" $! u with "Hw") as "(Hreader & Hw & Hclose)".
      iEval (rewrite (getattr_inputs hold _ _ _ _ Hargs)) in "Hraw".
      iDestruct "Hraw" as "[Hpair Hd]". iModIntro.
      iPoseProof ("Hcalls" $! (reader u) [x;n] u with "Hreader Hpair [$Ht $Hw]") as "Hcall".
      iApply ("Hcall" $! (slot d :: ks) Φ). iIntros (reply) "Hresult".
      iDestruct "Hresult" as (mid Hrun) "((Hreader & Hpair & Hvalue) & Hmid)".
      iApply (wp_getattr_reply reader missing clear arity p member runtime hold δ
        d reply ks mid with "Hclear Hcopy Hd Hvalue Hmid").
      iIntros (out t Hfinish) "Hd Hout [Ht Hw]".
      iMod ("Hclose" with "Hreader Hw") as "Hw". iModIntro.
      iApply "Hreturn". iExists t.
      rewrite (getattr_inputs hold _ _ _ _ Hargs). iFrame. iPureIntro.
      apply (proj2 (member_getattr reader missing clear arity p member f raw u out t)).
      rewrite /AttrService.action Hargs. by exists reply,mid.
    - iDestruct ("Hwrong" $! raw w with "[//] Hw") as "[%Hen Hraise]".
      iApply (advance (AttrService.Enter raw) ks (w,None) with "Ht").
      { destruct Hen as (e & t & Herr). do 2 eexists. by eapply AttrService.Invalid. }
      iIntros (act u Hmove) "Ht".
      change (move (AttrService.Enter raw) (w,None) act u) in Hmove.
      inversion Hmove as [|xs a e b Hinput Herr| |]; subst; first congruence.
      iMod ("Hraise" with "[//]") as "Hw". iModIntro.
      iApply "Hreturn". iExists u. iFrame. iPureIntro.
      apply (proj2 (member_getattr reader missing clear arity p member f raw w (Raised e) u)).
      rewrite /AttrService.action Hargs. by exists e.
  Qed.
End Adapter.
