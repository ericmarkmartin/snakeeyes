From Stdlib Require Import ZArith.
From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Length.
From SnakeEyes.Palladium Require Import Language.

(* Names are resolved independently in the object and scalar stacks.
   Each binding shadows an older binding until this frame exits. *)
Inductive named (Name F : Type) :=
  | NCopy (target source : Name) (next : named Name F)
  | NCall (callback : F) (source : Name) (next : named Name F)
  | NReturnLength (source : Name)
  | NReturnConstant (value : Z)
  | NBindLength (target source : Name) (next : named Name F)
  | NIfZero (register : Name) (zero nonzero : named Name F)
  | NReturnScalar (register : Name)
  | NBindItem (target source : Name) (index : Z) (next : named Name F)
  | NTryCall (callback : F) (source : Name) (success : named Name F)
      (exception_name : Name) (failure : named Name F)
  | NRaiseLocal (source : Name).
Arguments NCopy {Name F} _ _ _.
Arguments NCall {Name F} _ _ _.
Arguments NReturnLength {Name F} _.
Arguments NReturnConstant {Name F} _.
Arguments NBindLength {Name F} _ _ _.
Arguments NIfZero {Name F} _ _ _.
Arguments NReturnScalar {Name F} _.
Arguments NBindItem {Name F} _ _ _ _.
Arguments NTryCall {Name F} _ _ _ _ _.
Arguments NRaiseLocal {Name F} _.

Fixpoint fetch `{EqDecision Name} {A} (x : Name) (env : list (Name * A)) :=
  match env with
  | [] => None
  | (y,v)::rest => if decide (x = y) then Some v else fetch x rest
  end.

Inductive named_process (Name Id F : Type) :=
  | NamedFrame (xs : list (Name * Id)) (zs : list (Name * Z)) (body : named Name F)
  | NamedFinished (out : outcome Id)
  | NamedCatching (xs : list (Name * Id)) (zs : list (Name * Z)) (error : Id)
      (target : Name) (failure : named Name F).
Arguments NamedFrame {Name Id F} _ _ _.
Arguments NamedFinished {Name Id F} _.
Arguments NamedCatching {Name Id F} _ _ _ _ _.

Definition named_finished {Name Id F} (p : named_process Name Id F) :=
  match p with NamedFinished out => Some out | _ => None end.

Section NamedSemantics.
  Context `{EqDecision Name} {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Local Notation term := (named_process Name Id F).
  Local Notation state := (machine_state W Id).

  (* This relation uses name lookup directly. No target instruction or
     name-resolution algorithm occurs in any of the rules. *)
  Inductive named_step : term -> state -> term -> state -> Prop :=
    | NCopyStep xs zs y x v next w :
        fetch x xs = Some v ->
        named_step (NamedFrame xs zs (NCopy y x next)) (w,None)
          (NamedFrame ((y,v)::xs) zs next) (w,None)
    | NCallStep xs zs f x v next w r after :
        fetch x xs = Some v -> invoke_callback m f v w r after ->
        named_step (NamedFrame xs zs (NCall f x next)) (w,None)
          (match r with
           | Returned _ => NamedFrame xs zs next
           | Raised e => NamedFinished (Raised e)
           end) (after,Effects.pending r)
    | NLengthStep xs zs x v w r after :
        fetch x xs = Some v -> size_action m v w r after ->
        named_step (NamedFrame xs zs (NReturnLength x)) (w,None)
          (NamedFinished (length_result r)) (after,Effects.pending r)
    | NConstantStep xs zs z w :
        named_step (NamedFrame xs zs (NReturnConstant z)) (w,None)
          (NamedFinished (Returned z)) (w,None)
    | NBindLengthStep xs zs y x v next w r after :
        fetch x xs = Some v -> size_action m v w r after ->
        named_step (NamedFrame xs zs (NBindLength y x next)) (w,None)
          (match r with
           | Returned n => NamedFrame xs ((y,length_Z n)::zs) next
           | Raised e => NamedFinished (Raised e)
           end) (after,Effects.pending r)
    | NIfZeroStep xs zs x z yes no w :
        fetch x zs = Some z ->
        named_step (NamedFrame xs zs (NIfZero x yes no)) (w,None)
          (NamedFrame xs zs (if decide (z = 0%Z) then yes else no)) (w,None)
    | NScalarStep xs zs x z w :
        fetch x zs = Some z ->
        named_step (NamedFrame xs zs (NReturnScalar x)) (w,None)
          (NamedFinished (Returned z)) (w,None)
    | NBindItemStep xs zs y x n v next w r after :
        fetch x xs = Some v -> read_payload m n v w r after ->
        named_step (NamedFrame xs zs (NBindItem y x n next)) (w,None)
          (match r with
           | Returned item => NamedFrame ((y,item)::xs) zs next
           | Raised e => NamedFinished (Raised e)
           end) (after,Effects.pending r)
    | NTryCallStep xs zs f x v yes y no w r after :
        fetch x xs = Some v -> invoke_callback m f v w r after ->
        named_step (NamedFrame xs zs (NTryCall f x yes y no)) (w,None)
          (match r with
           | Returned _ => NamedFrame xs zs yes
           | Raised e => NamedCatching xs zs e y no
           end) (after,Effects.pending r)
    | NCaptureStep xs zs e y no w :
        named_step (NamedCatching xs zs e y no) (w,Some e)
          (NamedFrame ((y,e)::xs) zs no) (w,None)
    | NRaiseStep xs zs x e w :
        fetch x xs = Some e -> exception_instance m w e ->
        named_step (NamedFrame xs zs (NRaiseLocal x)) (w,None)
          (NamedFinished (Raised e)) (w,Some e).

  Definition named_primitive p σ (events : list unit) q τ forks :=
    events = [] ∧ forks = ([] : list term) ∧ named_step p σ q τ.

  Lemma named_laws : LanguageMixin NamedFinished named_finished named_primitive.
  Proof.
    constructor.
    - done.
    - intros [xs zs body|out|xs zs e y no] v; by simpl; intros [= <-].
    - intros p σ obs q τ forks (_ & _ & Hstep). by destruct Hstep.
  Qed.

  Definition named_machine : language := Language named_laws.
End NamedSemantics.
