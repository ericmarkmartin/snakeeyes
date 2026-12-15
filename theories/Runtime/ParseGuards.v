From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs Calls ParseArgs ParseUnits ParseSimple.

Inductive guard (O : Type) :=
| AnyObject
| BuiltinBytes
| BuiltinByteArray
| BuiltinText
| OfType (target : O).
Arguments AnyObject {O}.
Arguments BuiltinBytes {O}.
Arguments BuiltinByteArray {O}.
Arguments BuiltinText {O}.
Arguments OfType {O} _.

Definition spelling {O} (g : guard O) : text :=
  match g with
  | AnyObject => [79%Z]
  | BuiltinBytes => [83%Z]
  | BuiltinByteArray => [89%Z]
  | BuiltinText => [85%Z]
  | OfType _ => [79%Z;33%Z]
  end.

Record guard_model (W O E : Type) := Guards {
  arguments : parser W O E;
  calls : call_model W O E;
  codecs : codec_model W O E;
  mismatch : guard O -> O -> W -> E -> W -> Prop
}.
Arguments arguments {W O E} _.
Arguments calls {W O E} _.
Arguments codecs {W O E} _.
Arguments mismatch {W O E} _.

Definition present {A} (o : option A) :=
  match o with Some _ => true | None => false end.

Section Check.
  Context {W O E : Type}.
  Variable m : guard_model W O E.

  (* O! asks for an actual subtype of a real type. It bypasses both
     __instancecheck__ and the object's apparent __class__. S, Y and U
     test for a native payload, including payloads on subclasses. *)
  Definition passes g w x :=
    match g with
    | AnyObject => true
    | OfType t => subtype (calls m) w (actual_type (calls m) w x) t
    | BuiltinBytes => present (buffer (codecs m) Bytes w x)
    | BuiltinByteArray => present (buffer (codecs m) ByteArray w x)
    | BuiltinText => present (payload (strings (codecs m)) w x)
    end.

  (* Remember the world of each borrow. If a subsequent unit fails and
     formatting an error runs a callback, historical addresses alone do
     not certify that a borrow is still usable in the resulting world. *)
  Definition check g x : effect W (W * O) E :=
    fun w => if passes g w x then succeed (w,x) w else reject (mismatch m g x) w.

  Definition guarded := simple (arguments m) spelling check.

  Lemma checked_type cls x w out after :
    subtype (calls m) w (actual_type (calls m) w x) cls = true ->
    check (OfType cls) x w out after -> out = Returned (w,x) /\ after = w.
  Proof. intros H. by rewrite /check /passes H. Qed.

  Lemma rejected_type cls x w out after :
    subtype (calls m) w (actual_type (calls m) w x) cls = false ->
    check (OfType cls) x w out after ->
    exists e, out = Raised e /\ mismatch m (OfType cls) x w e after.
  Proof. intros H. by rewrite /check /passes H. Qed.

  Lemma late_rejection cls g x y w r after :
    subtype (calls m) w (actual_type (calls m) w x) cls = true ->
    passes g w y = false ->
    collect check [OfType cls;g] [x;y] w r after ->
    exists e, r = Answer [Stored (w,x); Refused] (Raised e) /\ mismatch m g y w e after.
  Proof.
    intros Hfirst Hsecond [a [mid [Ha H]]].
    destruct (checked_type _ _ _ _ _ Hfirst Ha) as [-> ->].
    destruct H as (tail & (b & final & Hb & Htail) & ->).
    rewrite /check Hsecond in Hb. destruct Hb as (e & -> & He).
    destruct Htail as [-> ->]. by exists e.
  Qed.
End Check.
