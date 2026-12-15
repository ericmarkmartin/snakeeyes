From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Lookup Names Calls VectorCall VariadicCalls StackCall.
From SnakeEyes.Iris Require Import Contract Effects Bind Methods BuildDrain StackReserve.

(* PyObject_CallMethod performs both checks before it begins converting
   arguments. The callable's strong reference survives through the call
   and is released on both exits, including a failed callability check. *)
Section Method.
  Context {Σ : gFunctors} {W Key Slot E : Type} `{Countable Id}.
  Variable m : variadic_model W Id Key Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable svc : services Σ Id E.
  Local Notation result := (api_result Id E).
  Local Notation step := (program Σ result).
  Local Notation route := (Calls.dispatch (calls (vectors m))).

  Variable before after : iProp Σ.
  Variable work : Id -> bool -> effect W Id E.
  Variable start : Id -> step.
  Variable check : binding Σ Id (api_result unit E).

  Definition callable f : effect W unit E := λ w,
    match route w f with
    | NotCallable => reject (not_callable m f) w
    | _ => succeed tt w
    end.

  Definition check_spec :=
    (□ ∀ f w, hold f -∗ runtime w None -∗
      run_effect runtime check f (callable f) w (λ _ _, hold f))%I.
  Definition start_spec :=
    (∀ f, executes runtime hold before after (hold f) (work f) (start f))%I.

  Definition checked f : step :=
    invoke check f (λ ok,
      match ok with
      | Raised e => finish (Raised e)
      | Returned _ => start f
      end).
  Definition selected f (used : bool) : effect W Id E := λ w out final,
    match route w f with
    | NotCallable => used = false /\ reject (not_callable m f) w out final
    | _ => work f used w out final
    end.

  Lemma checked_ready f :
    check_spec -∗ □ start_spec -∗
    executes runtime hold before after (hold f) (selected f) (checked f).
  Proof.
    iIntros "#Hcheck #Hstart !>" (w) "Hin Hf Hw".
    iApply (run_wand with "(Hcheck Hf Hw)"). iIntros (ok) "H".
    iDestruct "H" as (mid Htest) "[Hf Hw]".
    rewrite /callable in Htest. destruct ok as [[]|e].
    - have Hcall : ∀ used out final, selected f used w out final ↔ work f used w out final.
      { intros used out final. rewrite /selected.
        destruct (route w f); try done. by destruct Htest as (e & Hbad & _). }
      have -> : mid = w.
      { destruct (route w f); try by apply Htest. by destruct Htest as (e & Hbad & _). }
      iApply (run_wand with "(Hstart Hin Hf Hw)"). iIntros (out) "H".
      iDestruct "H" as (used last Hrun) "H". iExists used,last. iFrame.
      by iPureIntro; apply Hcall.
    - iExists false,mid. iSplit; last by iFrame.
      iPureIntro. rewrite /selected. destruct (route w f); try by destruct Htest as [Hbad _].
      destruct Htest as (err & [= <-] & He). split; first done. by exists e.
  Qed.

  Variable receiver : iProp Σ.
  Variable x : Id.
  Variable key : text.
  Variable lookup : step.
  Definition lookup_spec :=
    (□ ∀ w, receiver -∗ runtime w None -∗
      run_effect runtime lookup tt (read_name (names m) Attribute x key) w
        (λ out _, receiver ∗ success_refs hold out))%I.

  Definition method := invoke lookup tt (λ found,
    match found with
    | Raised e => finish (Raised e)
    | Returned f => invoke (checked f) tt (λ out,
        invoke (drop svc) f (λ _, finish out))
    end).

  Theorem method_ready :
    drop_spec (builder m) runtime hold svc -∗ lookup_spec -∗
    check_spec -∗ □ start_spec -∗
    executes runtime hold before after receiver (named_with m x key work) method.
  Proof.
    iIntros "#Hdrop #Hlookup #Hcheck #Hstart !>" (w) "Hin Hx Hw".
    iApply (run_wand with "(Hlookup Hx Hw)"). iIntros (found) "H".
    iDestruct "H" as (mid Hread) "[[Hx Hf] Hw]". destruct found as [f|e].
    - iPoseProof (checked_ready f with "Hcheck Hstart") as "#Hcall".
      iApply (run_wand with "(Hcall Hin Hf Hw)"). iIntros (out) "H".
      iDestruct "H" as (used last Hstep) "(Hback & Hf & Hr & Hw)".
      iApply (run_wand with "(Hdrop Hf Hw)"). iIntros (_) "H".
      iDestruct "H" as (final Hrelease) "Hw".
      iExists used,final. iFrame. iPureIntro.
      exists (Returned f),mid. split; first done. by exists last.
    - iExists false,mid. iSplit; last by iFrame. iPureIntro. by exists (Raised e),mid.
  Qed.
End Method.
