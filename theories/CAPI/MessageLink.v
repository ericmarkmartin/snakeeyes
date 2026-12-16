From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Warnings FormattedErrors UnicodeFormat.
From SnakeEyes.Iris Require Import Contract Adoption LengthConversion MessageProduction.
Require SnakeEyes.Iris.Indicator.
Require SnakeEyes.Iris.MessageError SnakeEyes.Iris.MessageWarning SnakeEyes.Iris.BuildCall.
From SnakeEyes.CAPI Require Import Binding Exception Indicator Reference Status Raise Ssize
  ObjectCall Unary BuildInput BuildCall FormatArgs UnicodeFormat FormatAlerts.

(* Simulation is stated before choosing any interpretation of the
   argument handles. It includes the C return convention on both exits. *)
Definition realizes {Σ A R} (worker entry : binding Σ A R) :=
  (□ ∀ a Φ, run worker a Φ -∗ run entry a Φ)%I.

Section Link.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver unicode owned : loc -> O -> iProp Σ.
  Local Notation borrowed := (loans receiver unicode).
  Local Notation hold := (held pointer_value owned).

  Definition produce {B} (call : format_arg * B -> expr) :=
    capture runtime pointer_value owned (projected_binding call id).

  Lemma producer {B} (source : B -> input O -> iProp Σ) call :
    Iris.BuildCall.spec runtime fmt source borrowed borrowed (operation m)
      (object_binding owned call) -∗
    MessageProduction.spec runtime hold fmt source borrowed (operation m) (produce call).
  Proof. apply from_public. Qed.

  Variable em : error_format W O E.
  Variable reset : binding Σ unit unit.
  Variable set : binding Σ (loc * loc) unit.
  Variable release : binding Σ loc unit.

  Definition error_services :=
    (Iris.Indicator.clear_spec runtime (clear em) reset ∗
     MessageError.test_spec runtime owned wp_if_precond ∗
     MessageError.set_spec em runtime (present receiver) owned set ∗
     MessageError.release_spec em runtime owned release)%I.

  Definition error_path {B} (call : format_arg * B -> expr) :=
    MessageError.implement pointer_value wp_if_precond reset (projected_binding call id) set release.

  Lemma link_error {B} (source : B -> input O -> iProp Σ) make call :
    error_services -∗
    Iris.BuildCall.spec runtime fmt source borrowed borrowed (operation m)
      (object_binding owned make) -∗
    realizes (error_path make) (null_binding call) -∗
    MessageError.spec em runtime (present receiver) fmt source borrowed (operation m)
      (null_binding call).
  Proof.
    iIntros "(Hreset & Htest & Hset & Hdrop) Hmake #Hbody".
    iPoseProof (MessageError.from_services em runtime (present receiver) fmt source borrowed
      (operation m) pointer_value owned wp_if_precond reset (projected_binding make id) set release
      with "Hreset Hmake Htest Hset Hdrop") as "#Hapi".
    iIntros "!>" (h f b cls x saved w) "Hcls Hin Hw".
    iApply ("Hbody" $! (h,f,b)). by iApply ("Hapi" with "Hcls Hin Hw").
  Qed.

  Theorem error_direct ks make entry :
    error_services -∗ api m runtime receiver unicode owned ks make -∗
    realizes (error_path (build_call make)) (null_binding (error_call entry)) -∗
    error_api m runtime receiver unicode em ks entry.
  Proof. apply (link_error (FormatAlerts.direct ks)). Qed.

  Theorem error_cursor project make entry :
    error_services -∗ via_list m runtime receiver unicode owned project make -∗
    realizes (error_path (cursor_call make)) (null_binding (list_call entry)) -∗
    cursor_api m runtime receiver unicode em project entry.
  Proof. apply (link_error (BuildCall.cursor args project)). Qed.

  Variable drop : binding Σ O unit.
  Variable wm : warning_format W O E.
  Variable issue : loc -> val -> binding Σ O (api_result unit E).

  Definition warning_services which :=
    (MessageWarning.issue_spec wm which runtime (live_argument receiver) index_value
       (operation m) hold issue ∗
     drop_value_spec runtime hold (Warnings.release (base wm)) drop)%I.

  Definition warning_path make :=
    MessageWarning.implement (produce (build_call make)) issue drop.

  Theorem warning_direct which ks make entry :
    warning_services which -∗ api m runtime receiver unicode owned ks make -∗
    realizes (warning_path make) (int_binding status_code (warning_call entry)) -∗
    warning_api m runtime receiver unicode wm which ks entry.
  Proof.
    iIntros "[Hissue Hdrop] Hmake #Hbody".
    iPoseProof (producer (FormatAlerts.direct ks) (build_call make) with "Hmake") as "Hmake".
    iPoseProof (MessageWarning.from_services wm which runtime (live_argument receiver)
      index_value fmt (FormatAlerts.direct ks) borrowed (operation m) hold
      (produce (build_call make)) issue drop with "Hmake Hissue Hdrop") as "#Hapi".
    iIntros "!>" (h v f b first level x w Hallow) "Hlive Hin Hw".
    iApply ("Hbody" $! (h,v,f,b)).
    by iApply ("Hapi" $! h v f b first level x w with "[//] Hlive Hin Hw").
  Qed.
End Link.
