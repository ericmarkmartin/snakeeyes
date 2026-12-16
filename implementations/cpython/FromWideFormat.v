From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Metadata Writer
  FormatNumber FormatSyntax FormatFields UnicodeFormat.
From SnakeEyes.CAPI Require Import FormatArgs UnicodeFormat.
From SnakeEyes.CPython Require Import FromWideWord.
Require SnakeEyes.CAPI.VaList.

Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition fw_template := ascii "character U+%x is not in range [U+0000; U+%x]".
Definition fw_prefix := ascii "character U+".
Definition fw_middle := ascii " is not in range [U+0000; U+".
Definition fw_hex := Unsigned LowerHex.

Definition fw_format_input {O : Type} (c : Z) : input O :=
  (fw_template,
    [Copy fw_prefix; Field ordinary (Number Standard fw_hex (as_word c));
     Copy fw_middle; Field ordinary (Number Standard fw_hex 1114111); Copy [93]]).

Lemma fw_parses {O} c :
  accepts (max_int ssize_t) fw_template (fw_format_input (O:=O) c).2.
Proof. split; first done. repeat constructor; done. Qed.

Definition fw_format_args c :=
  [VaList.Integer u32 (as_word c); VaList.Integer u32 1114111].

Lemma fw_arguments {O} c :
  args (fw_format_input (O:=O) c) = fw_format_args c.
Proof. done. Qed.

(* The second source argument is the positive int constant 0x10ffff.
   The unsigned conversion reads the same bytes at the pinned ABI. *)
Lemma fw_limit_argument :
  1114111 ∈ i32 ∧ 1114111 ∈ u32 ∧ i2v 1114111 i32 = i2v 1114111 u32.
Proof. done. Qed.

Definition fw_chunks c :=
  [fw_prefix; number ordinary fw_hex (as_word c); fw_middle; number ordinary fw_hex 1114111; [93]].
Definition fw_message c := concat (fw_chunks c).

Example fw_negative_unit :
  fw_message (-1) = ascii "character U+ffffffff is not in range [U+0000; U+10ffff]".
Proof. vm_compute. reflexivity. Qed.

Example fw_high_unit :
  fw_message 1114112 = ascii "character U+110000 is not in range [U+0000; U+10ffff]".
Proof. vm_compute. reflexivity. Qed.

Section Message.
  Context {W O E : Type}.
  Variable m : model W O loc E.

  Theorem fw_rendered c w y after :
    operation m (fw_format_input c) w (Returned y) after ->
    string_view (strings m) after y (fw_message c).
  Proof.
    intros H. apply built in H as (content & mid & Hdone & Hresult).
    have -> : fw_message c = content.
    { symmetry. exact (copied (writer m) (fw_chunks c) [] w content mid Hdone). }
    done.
  Qed.
End Message.
