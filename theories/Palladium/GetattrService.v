From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  Lookup ExceptionFilter FilteredLookup BuiltinGetattr.

(* Positional arguments have already been evaluated. Only exceptions
   from the pair lookup enter the filter. The third argument is an
   object identity and never a thunk for computing the default. *)
Module AttrService.
  Definition unpack {Id} (raw : list Id) :=
    match raw with
    | [x;n] => Some (x,n,None)
    | [x;n;d] => Some (x,n,Some d)
    | _ => None
    end.

  Definition recover {Id E} (missing : E -> bool) (saved : option Id)
      (reply : api_result Id E) :=
    match saved,reply with
    | Some d,Raised e => if missing e then Some (d,e) else None
    | _,_ => None
    end.

  Inductive code (Id E : Type) :=
    | Enter (raw : list Id)
    | Resume (saved : option Id) (reply : api_result Id E).
  Arguments Enter {Id E} _.
  Arguments Resume {Id E} _ _.

  Section Service.
    Context {W Id E : Type}.
    Variable reader : W -> Id.
    Variable missing : E -> bool.
    Variable clear : E -> W -> W -> Prop.
    Variable arity : list Id -> W -> E -> W -> Prop.
    Local Notation signal := (command Id E (code Id E) (option Id)).

    Inductive step : code Id E -> W * option E -> signal -> W -> Prop :=
      | Begin raw w x n d :
          unpack raw = Some (x,n,d) ->
          step (Enter raw) (w,None) (Request (reader w) [x;n] d) w
      | Invalid raw w e t :
          unpack raw = None -> arity raw w e t ->
          step (Enter raw) (w,None) (Respond (Raised e)) t
      | Forward saved reply w :
          recover missing saved reply = None ->
          step (Resume saved reply) (w,pending reply) (Respond reply) w
      | UseDefault saved reply w d e t :
          recover missing saved reply = Some (d,e) -> clear e w t ->
          step (Resume saved reply) (w,pending reply) (Respond (Returned d)) t.

    Definition service : participant W Id E unit (code Id E) (option Id) :=
      Participant (λ _ _, Enter) step Resume.

    Definition finish saved reply : effect W Id E :=
      match recover missing saved reply with
      | None => λ w r u, r = reply ∧ u = w
      | Some (d,e) => λ w r u, r = Returned d ∧ clear e w u
      end.

    Variable calls : positional W Id E.

    Definition action raw : effect W Id E :=
      match unpack raw with
      | None => reject (arity raw)
      | Some (x,n,saved) => λ w r u,
          ∃ reply mid, calls (reader w) [x;n] w reply mid ∧ finish saved reply mid r u
      end.

    Lemma pair x n w r t :
      action [x;n] w r t <-> calls (reader w) [x;n] w r t.
    Proof.
      split; first by intros (out & mid & Hcall & -> & ->).
      intros Hcall. by exists r,t.
    Qed.
  End Service.

  Section Builtin.
    Context {W Id E : Type}.
    Variable model : lookup_model W Id E.
    Variable reader : W -> Id.
    Variable arity : list Id -> W -> E -> W -> Prop.
    Variable calls : positional W Id E.
    Local Notation missing := (is_missing model Attribute).
    Local Notation clear := (clear_missing model).
    Local Notation run := (action reader missing clear arity calls).
    Hypothesis lookup : ∀ x n w r t, calls (reader w) [x;n] w r t <->
      get model Attribute x n w r t.

    Lemma triple x n d w r t :
      direct_lookup model Attribute w x = None ->
      run [x;n;d] w r t <-> with_default model x n d w r t.
    Proof.
      intros Hslot. split.
      - intros ([v|e] & u & Hcall & Hfinish); apply lookup in Hcall.
        + exists (Returned (Some v)),u. split; last done.
          by apply (optional_slot _ _ _ _ _ _ _ Hslot), capture_found.
        + rewrite /finish /recover in Hfinish. destruct (missing e) eqn:Hmatch.
          * destruct Hfinish as [-> Hclear]. exists (Returned None),t. split; last done.
            apply (optional_slot _ _ _ _ _ _ _ Hslot), capture_absent. by exists e,u.
          * exists (Raised e),u. split; last done.
            by apply (optional_slot _ _ _ _ _ _ _ Hslot), capture_error.
      - intros ([[v|]|e] & u & Hrun & Hrest); apply (optional_slot _ _ _ _ _ _ _ Hslot) in Hrun.
        + apply capture_found in Hrun. exists (Returned v),u. split; last done. by apply lookup.
        + apply capture_absent in Hrun as (e & mid & Hget & Hmatch & Hclear).
          exists (Raised e),mid. split; first by apply lookup.
          destruct Hrest as [-> ->]. by rewrite /finish /recover Hmatch.
        + apply capture_error in Hrun as [Hget Hmatch].
          exists (Raised e),u. split; first by apply lookup.
          by rewrite /finish /recover Hmatch.
    Qed.

    (* This service implements the slot route of optional lookup.
       A runtime with a direct probe can supply a separate refinement. *)
    Theorem builtin raw w r t :
      (∀ x, direct_lookup model Attribute w x = None) ->
      run raw w r t <-> builtin_getattr model arity raw w r t.
    Proof.
      intros Hslot. destruct raw as [|x [|n [|d [|extra rest]]]]; try done.
      - rewrite pair. apply lookup.
      - apply triple, Hslot.
    Qed.
  End Builtin.
End AttrService.
