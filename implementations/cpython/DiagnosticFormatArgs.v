From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Metadata Writer
  FormatNumber FormatSyntax FormatFields UnicodeFormat.
From SnakeEyes.CAPI Require Import FormatArgs UnicodeFormat.
Require SnakeEyes.CAPI.VaList.

Local Open Scope string_scope.
Local Open Scope list_scope.

Definition diagnostic_template := ascii "%s:%d: bad argument to internal function".
Definition diagnostic_suffix := ascii ": bad argument to internal function".
Definition tuple_filename := ascii "Objects/tupleobject.c".

Definition diagnostic_input {O : Type} (file : loc) bytes (line : Z) : input O :=
  (diagnostic_template,
    [Field ordinary (Data Narrow (file,bytes)); Copy [58];
     Field ordinary (Number Standard Signed line); Copy diagnostic_suffix]).

Lemma diagnostic_parses {O} file bytes line :
  accepts (max_int ssize_t) diagnostic_template (diagnostic_input (O:=O) file bytes line).2.
Proof. split; first done. repeat constructor; done. Qed.

Definition file_line (file : loc) (line : Z) :=
  [VaList.Ptr VaList.CString file; VaList.Integer i32 line].

Lemma diagnostic_arguments {O} file bytes line :
  args (diagnostic_input (O:=O) file bytes line) = file_line file line.
Proof. done. Qed.

Definition diagnostic_chunks (line : Z) := [[58]; number ordinary Signed line; diagnostic_suffix].
Definition diagnostic_content bytes line :=
  narrow ordinary bytes ++ concat (diagnostic_chunks line).

Example negative_size_text :
  diagnostic_content tuple_filename 38 = ascii "Objects/tupleobject.c:38: bad argument to internal function".
Proof. vm_compute. reflexivity. Qed.

Example shared_tuple_text :
  diagnostic_content tuple_filename 118 = ascii "Objects/tupleobject.c:118: bad argument to internal function".
Proof. vm_compute. reflexivity. Qed.

Section Contents.
  Context {W O E : Type}.
  Variable m : model W O loc E.

  (* A successful conversion of the temporary filename determines the
     first field. The other jobs only copy literals and signed digits. *)
  Theorem diagnostic_rendered file bytes line w y after :
    operation m (diagnostic_input file bytes line) w (Returned y) after ->
    string_view (strings m) after y (diagnostic_content bytes line).
  Proof.
    intros H. apply built in H as (content & mid & Hdone & Hresult).
    inversion Hdone as [|job tail prefix start data next result final Hfirst Hrest]; subst.
    apply (produced m (decode m Narrow (clip ordinary bytes)) (pad ordinary))
      in Hfirst as (obj & made & raw & copied_at & Hmade & Hraw & -> & _).
    destruct Hmade as [_ [Hmade _]]. destruct Hraw as [Hraw _].
    rewrite Hmade in Hraw. injection Hraw as Heq. subst raw.
    have -> : diagnostic_content bytes line = content.
    { symmetry. exact (copied (writer m) (diagnostic_chunks line)
        (narrow ordinary bytes) next content mid Hrest). }
    done.
  Qed.
End Contents.
