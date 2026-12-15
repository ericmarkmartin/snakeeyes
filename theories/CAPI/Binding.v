From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.CAPI Require Import Unary Reference Exception Status.
From SnakeEyes.Iris Require Import Contract.
Require SnakeEyes.Iris.Reference.

Section Binding.
  Context `{!refinedcG Σ}.
  Context {Argument Result : Type}.
  Variable call : Argument -> expr.

  (* An ABI value may encode several distinct logical results. The
     postcondition can distinguish them by the exception indicator. *)
  Definition caesium_binding (encodes : val -> Result -> Prop) :
      binding Σ Argument Result.
  Proof.
    refine {| run := λ arg Φ, (WP call arg {{ v, ∃ out, ⌜encodes v out⌝ ∗ Φ out }})%I |}.
    iIntros (arg Φ Ψ) "Hcall Hk". iApply (wp_wand with "Hcall").
    iIntros (v) "H". iDestruct "H" as (out) "[He Hout]".
    iExists out. iFrame. iApply ("Hk" with "Hout").
  Defined.

  (* Direct projection also handles a void call, using the unit type. *)
  Definition projected_binding (project : val -> Result) :
      binding Σ Argument Result.
  Proof.
    refine {| run := λ arg Φ, (WP call arg {{ v, Φ (project v) }})%I |}.
    iIntros (arg Φ Ψ) "Hcall Hk". iApply (wp_wand with "Hcall").
    iIntros (v) "Hv". iApply ("Hk" with "Hv").
  Defined.
End Binding.

(* The indicator ties the exception in a logical result to the runtime
   resource. A C integer by itself only determines the encoded value. *)
Section IntegerResult.
  Context `{!refinedcG Σ}.
  Context {Arg R W E : Type}.
  Variable encode : R -> Z.

  Definition int_binding (call : Arg -> expr) : binding Σ Arg (api_result R E) :=
    caesium_binding call (λ v out, val_to_Z v i32 = Some (encode_result encode (-1) out).1).

  Lemma int_result_equiv (runtime : W -> option E -> iProp Σ) out after v :
    int_result runtime encode out after v ⊣⊢
      ⌜val_to_Z v i32 = Some (encode_result encode (-1) out).1⌝ ∗
      runtime after (pending_error out).
  Proof. by destruct out. Qed.
End IntegerResult.

Definition pointer_value v (h : option loc) :=
  match h with
  | None => val_to_loc v = Some NULL_loc
  | Some p => val_to_loc v = Some p /\ p.2 <> 0
  end.

(* Keep the original C-facing contracts. Their resource obligations are
   the specializations of the language-neutral reference protocols. *)
Section References.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.

  Lemma optional_ref_equiv obj v :
    optional_ref owned_ref obj v ⊣⊢ Iris.Reference.optional_owned pointer_value owned_ref obj v.
  Proof. by destruct obj. Qed.

  Lemma object_post_equiv action v :
    object_post runtime owned_ref action v ⊣⊢
      Iris.Reference.owned_post runtime pointer_value owned_ref action v.
  Proof.
    apply bi.exist_proper. intros out. apply bi.exist_proper. intros after.
    destruct out; done.
  Qed.

  Lemma borrowed_equiv live address w obj v :
    @borrowed W O live address w obj v <->
      Iris.Reference.current_borrow pointer_value live address w obj v.
  Proof. by destruct obj. Qed.

  Lemma incref_spec_equiv f :
    incref_spec runtime receiver owned_ref f ⊣⊢
    Iris.Reference.retain_spec runtime (live_argument receiver)
      (λ obj p, Iris.Reference.optional_owned pointer_value owned_ref obj (val_of_loc p))
      (projected_binding (call_ptr f) (λ _, tt)).
  Proof. done. Qed.

  Lemma decref_spec_equiv f :
    decref_spec runtime owned_ref release f ⊣⊢
    Iris.Reference.release_spec runtime pointer_value owned_ref release
      (projected_binding (λ v, Call (Val f) [Val v]) (λ _, tt)).
  Proof. done. Qed.

  Variable owned_exception : loc -> E -> iProp Σ.
  Variable release_exception : option E -> E -> W -> W -> Prop.

  Lemma get_raised_spec_equiv f :
    get_raised_spec runtime owned_exception f ⊣⊢
    Iris.Reference.take_spec runtime (Iris.Reference.optional_owned pointer_value owned_exception)
      (projected_binding (λ _ : unit, Call (Val f) []) id).
  Proof. done. Qed.

  Lemma set_raised_spec_equiv f :
    set_raised_spec runtime owned_exception release_exception f ⊣⊢
    Iris.Reference.replace_spec runtime (Iris.Reference.optional_owned pointer_value owned_exception)
      release_exception (projected_binding (λ v, Call (Val f) [Val v]) (λ _, tt)).
  Proof. done. Qed.
End References.
