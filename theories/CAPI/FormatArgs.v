From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text FormatSyntax FormatFields.
From SnakeEyes.CAPI Require Import CString Reference BuildInput.
Require SnakeEyes.CAPI.Vararg SnakeEyes.CAPI.VaList SnakeEyes.CAPI.WideText.
Local Open Scope list_scope.

Definition piece (O : Type) := FormatFields.piece (loc * O) (loc * text) loc.
Definition input (O : Type) := (text * list (piece O))%type.

Definition bound_args b :=
  match b with
  | Supplied n => [VaList.Integer i32 n]
  | _ => []
  end.

(* CPython uses ptrdiff_t even in the unsigned 't' cases. Limit
   those values to the range shared with the unsigned counterpart.
   On this platform intmax_t and Py_ssize_t are both long. *)
Definition integer_arg size kind n :=
  let signed := match kind with Signed => true | Unsigned _ => false end in
  match size with
  | Standard => VaList.Integer (if signed then i32 else u32) n
  | LongLong => VaList.LongLong signed n
  | Long | Size | Difference | Maximum => VaList.Integer (if signed then i64 else u64) n
  end.
Definition pointer k := match k with Narrow => VaList.CString | Wide => VaList.WideString end.
Definition nullable {A : Type} (x : option (loc * A)) :=
  match x with None => NULL_loc | Some p => p.1 end.

Section Inputs.
  Context {O : Type}.
  Local Notation op := (operand (loc * O) (loc * text) loc).
  Definition values (arg : op) :=
    match arg with
    | Number size kind n => [integer_arg size kind n]
    | Point n => [VaList.Integer i32 n]
    | Address p => [VaList.Ptr VaList.VoidPtr p]
    | Data k s => [VaList.Ptr (pointer k) s.1]
    | TextObject x | Show _ x => [VaList.Ptr VaList.Object x.1]
    | Choice k obj s => [VaList.Ptr VaList.Object (nullable obj); VaList.Ptr (pointer k) (nullable s)]
    end.

  Definition arguments (p : piece O) :=
    match p with
    | Field f a => bound_args (width f) ++ bound_args (precision f) ++ values a
    | _ => []
    end.
  Definition args (x : input O) := flat_map arguments x.2.
  Definition kinds (x : input O) := Vararg.classify <$> args x.
  Definition logical (p : piece O) := project snd snd id p.

  Context `{!refinedcG Σ}.
  Variable receiver unicode : loc -> O -> iProp Σ.

  Definition storage k (ptr : loc * text) :=
    (⌜0 ∉ ptr.2 ∧ character_count ptr.2 ≤ max_int ssize_t⌝ ∗
      match k with
      | Narrow => cstring ptr.1 ptr.2
      | Wide => WideText.source ptr.1 (-1) (Some ptr.2)
      end)%I.

  Definition permission (a : op) : iProp Σ :=
    match a with
    | TextObject x | Choice _ (Some x) _ => live_argument unicode x.1 (Some x.2)
    | Show _ x => live_argument receiver x.1 (Some x.2)
    | Data k s | Choice k None (Some s) => storage k s
    | Choice _ None None => False%I
    | Number Difference (Unsigned _) n => ⌜0 ≤ n ≤ max_int i64⌝%I
    | _ => emp%I
    end.

  Definition loan (p : piece O) :=
    match p with Field _ a => permission a | _ => emp%I end.
  Definition loans (x : input O) := ([∗ list] p ∈ x.2, loan p)%I.

  Definition fmt (f : format_arg) (x : input O) :=
    (⌜accepts (max_int ssize_t) x.1 x.2⌝ ∗ cstring_fraction f.1 f.2 x.1)%I.

  Lemma literal_percent f :
    cstring_fraction f.1 f.2 [37;37] -∗
    fmt f ([37;37],[Escape]).
  Proof.
    iIntros "H". iFrame. iPureIntro. split; [done|constructor; done].
  Qed.
End Inputs.
