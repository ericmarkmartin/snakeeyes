From iris.program_logic Require Import adequacy.
From SnakeEyes.Palladium Require Import Language Named Lowering Correspondence
  ReturnObject ReturnUpdate.

(* Pull back a whole terminating execution without reconstructing
   the named intermediate frames by hand. *)
Section Runs.
  Context `{EqDecision Name} {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.

  Lemma lift_lowered_steps (xs : list (Name * Id)) (zs : list (Name * Z))
      (body : named Name F) (c : code F) σ n out after :
    lower xs.*1 zs.*1 body = Some c ->
    nsteps (Λ := palladium m) n ([InFrame xs.*2 zs.*2 c],σ) [] ([Finished out],after) ->
    nsteps (Λ := named_machine m) n ([NamedFrame xs zs body],σ) [] ([NamedFinished out],after).
  Proof.
    intros Hcode Hrun.
    have Hframe : lower_process (NamedFrame xs zs body) = Some (InFrame xs.*2 zs.*2 c).
    { by rewrite /lower_process Hcode. }
    destruct (lower_backward_steps m _ _ _ _ _ _ Hframe Hrun) as (q & d & τ & Heq & Hq & Htrace).
    injection Heq as <- <-. have Hout := same_result _ _ Hq.
    destruct q; simpl in Hout; by inversion Hout; subst.
  Qed.
End Runs.

Section Programs.
  Context {Name F : Type}.

  Definition named_update (list_name item_name : Name) n (f : F) :=
    NBindItem item_name list_name n (NCall (Invoke f) list_name (NReturnObject item_name)).

  (* The item name must not shadow the receiver before the update.
     The object identities stored under those names may coincide. *)
  Lemma lower_named_update `{EqDecision Name} list_name item_name n f :
    list_name ≠ item_name ->
    lower [list_name] [] (named_update list_name item_name n f) = Some (read_update_return n f).
  Proof.
    intros Hfresh. rewrite /named_update /=. repeat case_decide; done.
  Qed.
End Programs.
