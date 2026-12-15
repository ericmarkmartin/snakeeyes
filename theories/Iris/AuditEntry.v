From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed Audit.
From SnakeEyes.Iris Require Import Contract Bind Methods BuildJob Audit AuditPhase.

Section Entries.
  Context {Σ : gFunctors} {W O C E H S : Type}.
  Variable m : audit_model W O C E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable bytes : S -> text -> iProp Σ.
  Variable optional : H -> option O -> iProp Σ.
  Local Notation status := (api_result unit E).

  Section Empty.
    Context {V : Type}.
    Variable hold : O -> iProp Σ.
    Variable saved_ref : option E -> V -> iProp Σ.
    Variable displace : option E -> E -> W -> W -> Prop.
    Variable check : program Σ (option bool).
    Variable take : program Σ V.
    Variable restore discard : binding Σ V unit.
    Variable send : S -> bool -> binding Σ O status.
    Variable drop : binding Σ O unit.
    Variable make : program Σ (api_result O E).

    Definition without_format :=
      dispatch (λ s, dispatch_event check take restore discard (send s) drop make).

    Theorem empty_entry :
      (□ ∀ s event, AuditPhase.spec m runtime hold saved_ref displace check take restore
        discard (send s) drop event (bytes s event)) -∗
      □ ready runtime hold (Job (empty_args m) make emp) -∗
      empty_spec m runtime bytes without_format.
    Proof.
      iIntros "#Hphase #Hmake !>" (s event w saved) "Hs Hw".
      iPoseProof (execute m runtime hold saved_ref displace check take restore discard (send s)
        drop event (bytes s event) (Job (empty_args m) make emp) emp%I saved w
        with "Hphase [] [] Hs Hw") as "H"; [by iIntros "_"|done|].
      iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (final Hrun) "($ & _ & Hw)". iExists final. by iFrame.
    Qed.
  End Empty.

  (* PySys_AuditTuple validates non-null input even with zero listeners.
     Only the successful type test permits the call with a literal O.
     The literal rule lends a string share for just that call. *)
  Variable inspect : binding Σ H (option bool).
  Variable fail : program Σ status.
  Variable no_args : binding Σ S status.
  Variable typed : binding Σ (S * H) status.
  Variable formatted : binding Σ (S * S * H) status.

  Definition select w (args : option O) :=
    match args with
    | None => None
    | Some x => Some (match contents (tuple_ops m) TuplePayload w x with
                      | Some _ => true | None => false end)
    end.
  Definition inspect_spec :=
    (□ ∀ h args w saved, ⌜admissible m w args⌝ -∗ optional h args -∗ runtime w saved -∗
      run inspect h (λ test, ⌜test = select w args⌝ ∗ optional h args ∗ runtime w saved))%I.

  Definition fail_spec :=
    (□ ∀ w saved, ⌜attached m w = true⌝ -∗ runtime w saved -∗
      run fail tt (λ out, ∃ e after, ⌜out = Raised e ∧ bad_arguments m saved w e after⌝ ∗
        runtime after (Some e)))%I.

  Definition literal_spec :=
    (□ ∀ s h Φ, (∀ q, bytes q format_O -∗ run formatted (s,q,h)
       (λ out, bytes q format_O ∗ Φ out)) -∗ run typed (s,h) Φ)%I.

  Definition tuple_entry : binding Σ (S * H) status :=
    dispatch (λ a, Bind.invoke inspect a.2 (λ result, match result with
      | None => Bind.invoke no_args a.1 finish
      | Some false => fail
      | Some true => Bind.invoke typed a finish
      end)).

  Theorem tuple_from_audit pack null_item :
    inspect_spec -∗ fail_spec -∗ literal_spec -∗
    empty_spec m runtime bytes no_args -∗
    single_spec m runtime bytes optional pack null_item formatted -∗
    tuple_spec m runtime bytes optional tuple_entry.
  Proof.
    iIntros "#Hinspect #Hfail #Hliteral #Hempty #Hone !>"
      (s h event args w saved Hadm) "Hs Hh Hw".
    iPoseProof ("Hinspect" $! h args w saved with "[//] Hh Hw") as "H".
    iApply (run_wand with "H"). iIntros (test) "(-> & Hh & Hw)".
    unfold select. destruct args as [x|]; last first.
    { iApply (run_wand with "(Hempty Hs Hw)"). by iIntros (out) "$"; iFrame. }
    destruct (contents (tuple_ops m) TuplePayload w x) as [xs|] eqn:Htuple.
    - iApply "Hliteral". iIntros (q) "Hq".
      iApply (run_single_tuple m runtime bytes optional pack null_item formatted
        s q h event x xs w saved Hadm Htuple with "Hone Hs Hq Hh Hw").
    - iApply (run_wand with "(Hfail [//] Hw)"). iIntros (out) "H".
      iDestruct "H" as (e after [-> Hfail]) "Hw". iFrame "Hh Hs".
      iExists after. iFrame. iPureIntro. rewrite /tuple Htuple. by exists e.
  Qed.
End Entries.
