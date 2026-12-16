From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Modules Codecs Text ImportCache
  CacheProgram CacheBuilder.
From SnakeEyes.Iris Require Import Contract Effects Methods ObjectCall Publication OperatorPhase
  Ownership Loan ScalarLoan LengthConversion RegisteredReply RegisteredStorage CountedTransition
  CacheInsert RegisteredBuilder DecodedLoan ImportCache CacheBytes Realization.

Section Framing.
  Context {Σ : gFunctors} {W E O A B : Type}.
  Variable inner : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable d : O.
  Local Notation outer := (pinned inner hold d).

  (* The decoded-name services leave the interpreter's mapping
     occurrence untouched. They need no access to that loan. *)
  Lemma with_pin (borrow : A -> iProp Σ) (result : B -> iProp Σ) action call :
    loan_operation inner borrow result action call -∗
    loan_operation outer borrow result action call.
  Proof.
    iIntros "#Hcall !>" (a w) "Ha [Hd Hw]".
    iApply (run_wand with "(Hcall Ha Hw)"). iIntros (r) "H".
    iDestruct "H" as (after Hrun) "[Hrefs Hw]". iExists after. by iFrame.
  Qed.

  Lemma drop_pinned release drop :
    drop_value_spec inner hold release drop -∗ drop_value_spec outer hold release drop.
  Proof.
    iIntros "#Hdrop !>" (x err w) "Hx [Hd Hw]".
    iApply (run_wand with "(Hdrop Hx Hw)"). iIntros (_) "H".
    iDestruct "H" as (after Hrun) "Hw". iExists after. by iFrame.
  Qed.
End Framing.

Section Bytes.
  Context `{Countable Id} {S : Type}.
  Variable b : builder S Id.
  Variable d : Id.
  Variable pool : object_heap Id.

  Definition supported :=
    RegisteredBuilder.supported b d pool ∧ ready pool Some (translate b) ∧ decodes b.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation m := (insertion b).
  Local Notation p := (callbacks b).
  Local Notation hold := (root γ).
  Local Notation inner := (registered γ pool η).
  Local Notation outer := (pinned inner hold d).
  Local Notation convert := (answer γ pool η Some (translate b)).
  Local Notation insert := (strong b d pool γ η).
  Local Notation release := (drop p γ pool η).

  Definition entry := DecodedLoan.decoded convert insert release.

  Lemma decode_ok :
    supported -> ⊢ decode_spec m outer hold scalar convert.
  Proof.
    intros (_ & Hr & Hd). iApply (with_pin inner hold d).
    iApply (certify pool γ η scalar Some (translate b)
      (decode_call (codec b) UTF8 None) Hr).
    intros bytes w out last. by apply decode_exact.
  Qed.

  Lemma release_ok :
    ⊢ drop_value_spec outer hold (release_value (module_ops m)) release.
  Proof. iApply (drop_pinned inner hold d). iApply (drop_ok p γ pool η). Qed.

  Theorem implement_bytes :
    supported -> ⊢ loan_operation outer scalar hold (add_bytes m true) entry.
  Proof.
    intros Hok.
    iApply (implement_ref m outer hold scalar convert insert release).
    - iApply (decode_ok Hok).
    - iApply (implement_strong b d pool γ η (proj1 Hok)).
    - iApply release_ok.
  Qed.

  Lemma realize_bytes : realizable entry.
  Proof. apply realize_decoded; [apply realize_answer|apply realize_strong|apply realize_counted]. Qed.

  (* Any handle convention implementing the input loan and strong
     publication can expose this entry through PyImport_AddModuleRef. *)
  Theorem export {Arg Value Hnd} receive denotes (owns : Hnd -> Id -> iProp Σ)
      (resolve : binding Σ Arg text)
      (publish : binding Σ (api_result Id Id) Value) :
    supported ->
    loan_spec outer receive scalar resolve -∗ publication_spec outer hold denotes owns publish -∗
    ref_spec m outer receive
      (owned_binding denotes owns (through_decode convert insert release resolve publish)).
  Proof.
    iIntros (Hok) "Hrecv Hpub".
    iApply (export_ref m outer hold scalar convert insert release receive denotes
      resolve publish owns with "Hrecv Hpub [] [] []").
    - iApply (decode_ok Hok).
    - iApply (implement_strong b d pool γ η (proj1 Hok)).
    - iApply release_ok.
  Qed.

  Theorem execute bytes w :
    supported -> outer w None ==∗ ∃ out after,
      ⌜add_bytes m true bytes w out after⌝ ∗
      success_refs hold out ∗ outer after (pending out).
  Proof.
    iIntros (Hok) "Hw".
    iPoseProof (implement_bytes Hok with "[] Hw") as "H"; first done.
    iMod (realize_bytes bytes _ with "H") as (out) "H".
    iDestruct "H" as (after Hrun) "[[_ Hout] Hw]".
    iModIntro. iExists out, after. by iFrame.
  Qed.
End Bytes.
