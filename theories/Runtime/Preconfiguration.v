From Stdlib Require Import List.
From SnakeEyes.Runtime Require Import Text Metadata.
Import ListNotations.

Inductive selection := SetProgram | SetHome.

Definition key which :=
  match which with SetProgram => ProgramName | SetHome => PythonHome end.

Definition stored (input : option text) :=
  match input with None | Some [] => None | Some s => Some s end.

Definition replace which value settings :=
  let update := Paths (explicit_path settings) (calculated_path settings)
                      (prefix settings) (exec_prefix settings) (program_full_path settings) in
  match which with
  | SetProgram => update value (python_home settings)
  | SetHome => update (program_name settings) value
  end.

Definition set which input := replace which (stored input).

(* The old storage has already been released when duplication fails.
   A fatal allocation failure has no normal result or Python error. *)
Inductive outcome := Installed (settings : paths) | FatalAllocation (cleared : paths).

Definition attempt which input settings (space : bool) :=
  let cleared := replace which None settings in
  match stored input with
  | None => Installed cleared
  | Some data => if space then Installed (replace which (Some data) cleared)
                 else FatalAllocation cleared
  end.

Lemma replace_last which first last settings :
  replace which last (replace which first settings) = replace which last settings.
Proof. destruct which; reflexivity. Qed.

Lemma set_last which first last settings :
  set which last (set which first settings) = set which last settings.
Proof. apply replace_last. Qed.

Lemma set_both name home settings :
  set SetHome home (set SetProgram name settings) =
  set SetProgram name (set SetHome home settings).
Proof. reflexivity. Qed.

Lemma set_field which input settings :
  field (set which input settings) (key which) = stored input.
Proof. destruct which; reflexivity. Qed.

Lemma other_field which input settings k :
  k <> key which -> field (set which input settings) k = field settings k.
Proof. destruct which, k; simpl; congruence. Qed.

Lemma returned which input settings space result :
  attempt which input settings space = Installed result <->
  result = set which input settings /\ (stored input = None \/ space = true).
Proof.
  unfold attempt, set. destruct (stored input) as [data|].
  - rewrite replace_last. destruct space; intuition congruence.
  - intuition congruence.
Qed.

Lemma allocation_failure which input settings result :
  attempt which input settings false = FatalAllocation result ->
  stored input <> None /\ result = replace which None settings /\
  field result (key which) = None.
Proof.
  unfold attempt. destruct (stored input); [|discriminate].
  intros H. injection H as <-. split; [discriminate|].
  split; [reflexivity|destruct which; reflexivity].
Qed.

(* _PyPathConfig_ReadGlobal fills only missing PyConfig fields. *)
Definition default_field settings which (explicit : option text) :=
  match explicit with Some _ => explicit | None => field settings (key which) end.

Lemma requested_default settings which input :
  default_field (set which input settings) which None = stored input.
Proof. apply set_field. Qed.

Lemma explicit_wins settings which input s :
  default_field (set which input settings) which (Some s) = Some s.
Proof. reflexivity. Qed.


Definition pair_settings second first_input second_input settings :=
  match second with
  | SetProgram => set SetProgram second_input settings
  | SetHome => set SetHome second_input (set SetProgram first_input settings)
  end.

Lemma pair_update second first_input second_input settings :
  set second second_input (set SetProgram first_input settings) =
  pair_settings second first_input second_input settings.
Proof. destruct second; [apply set_last|reflexivity]. Qed.

Lemma pair_name second first_input second_input settings :
  field (pair_settings second first_input second_input settings) ProgramName =
  stored (match second with SetProgram => second_input | SetHome => first_input end).
Proof. destruct second; reflexivity. Qed.
