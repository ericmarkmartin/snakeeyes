From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Audit.
From SnakeEyes.Iris Require Import Contract Bind Methods LengthConversion Reference
  AuditNative AuditHook AuditPython AuditDispatch AuditPhase.

(* Assemble both hook loops once. The bindings for the native call,
   probe and decoding may close over a physical event-name handle.
   Its contents are a proof parameter and are absent from the code. *)
Section Install.
  Context {Σ : gFunctors} {W O C E : Type}.
  Variable m : audit_model W O C E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold cursor access : O -> iProp Σ.
  Variable event : text.
  Variable bytes : iProp Σ.
  Local Notation status := (api_result unit E).
  Local Notation result := (api_result O E).
  Local Notation item := (api_result (option O) E).
  Variable load : binding Σ nat (option C).
  Variable native : binding Σ (C * O) status.
  Variable probe : binding Σ O unit.
  Variable query : program Σ (option O).
  Variable decode : program Σ result.
  Variable open_it : binding Σ O result.
  Variable next attr : binding Σ O item.
  Variable truth : binding Σ O (api_result bool E).
  Variable drop : binding Σ O unit.
  Variable switch : binding Σ tracing unit.
  Variable call : binding Σ (O * O * O) result.

  Definition notify :=
    AuditDispatch.send (AuditNative.entry load native) probe query decode open_it
      (AuditPython.entry next (AuditHook.entry attr truth drop switch call) drop switch) drop.

  Definition services :=
    (load_spec m runtime load ∗ AuditNative.call_spec m runtime hold event bytes native ∗
     probe_spec m runtime hold event bytes probe ∗ query_spec m runtime access query ∗
     decode_spec m runtime hold event bytes decode ∗ open_spec m runtime hold cursor access open_it ∗
     advance_spec m runtime hold cursor next ∗ attr_spec m runtime hold attr ∗
     test_spec m runtime hold truth ∗ switch_spec m runtime switch ∗
     AuditHook.call_spec m runtime hold call)%I.

  Theorem send :
    services -∗ drop_value_spec runtime hold (release m) drop -∗
    send_spec m runtime hold notify event bytes.
  Proof.
    iIntros "(#Hload & #Hnative & #Hprobe & #Hquery & #Hdecode & #Hopen &
      #Hnext & #Hattr & #Htruth & #Hswitch & #Hcall) #Hdrop".
    iApply (AuditDispatch.install m runtime hold cursor access event bytes
      with "[] Hprobe Hquery Hdecode Hopen [] Hdrop").
    - by iApply (AuditNative.install with "Hload Hnative").
    - iApply (AuditPython.install with "Hnext [] Hdrop Hswitch").
      iApply AuditHook.install. by repeat iSplit.
  Qed.

  Context {V : Type}.
  Variable saved_ref : option E -> V -> iProp Σ.
  Variable displace : option E -> E -> W -> W -> Prop.
  Variable check : program Σ (option bool).
  Variable take : program Σ V.
  Variable restore discard : binding Σ V unit.

  Theorem phase :
    services -∗ drop_value_spec runtime hold (release m) drop -∗
    check_spec m runtime check -∗ take_spec runtime saved_ref take -∗
    replace_spec runtime saved_ref displace restore -∗
    discard_spec m runtime saved_ref discard -∗
    AuditPhase.spec m runtime hold saved_ref displace check take restore discard notify drop event bytes.
  Proof.
    iIntros "Hservices #Hdrop Hcheck Htake Hrestore Hdiscard".
    iFrame "Hcheck Htake Hrestore Hdiscard". iSplit; last done.
    by iApply (send with "Hservices Hdrop").
  Qed.
End Install.
