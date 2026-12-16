From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text VectorArguments Evaluation Interop.
From SnakeEyes.Palladium Require Import ParameterPlan ParameterCall.

(* Exact strings can use the payload comparison performed by the
   parameter planner. Other objects may require user-defined equality. *)
#[local] Instance decide_codepoint z : Decision (codepoint z).
Proof. unfold codepoint. apply _. Defined.
#[local] Instance decide_layout {Id} l (args : parameters Id) labels :
  Decision (layout_valid l args labels).
Proof. unfold layout_valid. apply _. Defined.

Section Selection.
  Context {W Id : Type}.
  Variable tm : text_model W Id Id.
  Variable signature : W -> Id -> option (parameter_layout * list Id).
  Implicit Types (w : W) (f : Id) (args : vector_args Id).

  Definition declared_signature w f layout ds := signature w f = Some (layout,ds).

  Fixpoint exact_spellings w (keys : list Id) : option (list text) :=
    match keys with
    | [] => Some []
    | x :: rest =>
        if exact_string tm w x then
          match payload tm w x with
          | Some key => if bool_decide (Forall codepoint key)
              then cons key <$> exact_spellings w rest else None
          | None => None
          end
        else None
    end.

  Lemma spellings_exact w keys labels :
    exact_spellings w keys = Some labels <->
    Forall2 (λ x key, exact_string tm w x = true ∧ string_view tm w x key) keys labels.
  Proof.
    induction keys as [|x keys IH] in labels |- *.
    - destruct labels; [by split; constructor|by split; [done|inversion 1]].
    - cbn [exact_spellings]. split.
      + destruct (exact_string tm w x) eqn:Hx; last done.
        destruct (payload tm w x) as [key|] eqn:Hkey; last done.
        case_bool_decide as Hvalid; last done.
        intros (tail & Htail & ->)%fmap_Some. constructor; [by split|by apply IH].
      + destruct labels as [|key labels]; first by inversion 1.
        rewrite Forall2_cons. intros ([Hx [Hkey Hvalid]] & Htail).
        rewrite Hx Hkey bool_decide_true // (proj2 (IH _) Htail). done.
  Qed.

  (* The function and the argument identities are already known.
     Re-read the signature and defaults from the invocation world. *)
  Definition selected_packet w f args :=
    match signature w f, exact_spellings w (vector_keys args) with
    | Some (layout,ds), Some keys =>
        let p := Params args ds None None in
        if bool_decide (layout_valid layout p keys)
        then Some (Packet f layout p keys)
        else None
    | _, _ => None
    end.

  Lemma selected_exact w f args q :
    selected_packet w f args = Some q <->
      packet_valid tm declared_signature w q ∧ packet_function q = f ∧
      arguments (packet_args q) = args.
  Proof.
    unfold selected_packet. split.
    - destruct (signature w f) as [[l ds]|] eqn:Hsig; last done.
      destruct (exact_spellings w (vector_keys args)) as [keys|] eqn:Hkeys; last done.
      case_bool_decide as Hok; last done. intros [= <-]. split; last done.
      split; first done. split; first done. split; first done. split; first done.
      by apply spellings_exact.
    - destruct q as [g l [v ds named captured] keys]. rewrite /packet_valid /=.
      intros ((Hsig & -> & -> & Hok & Hkeys) & -> & ->).
      unfold declared_signature in Hsig.
      by rewrite Hsig (proj2 (spellings_exact _ _ _) Hkeys) bool_decide_true.
  Qed.
End Selection.

Section Invocation.
  Context {W Id Frame Native : Type}.
  Variable tm : text_model W Id Id.
  Variable signature : W -> Id -> option (parameter_layout * list Id).
  Variable report : call_packet Id -> W -> Id -> W -> Prop.
  Variable m : call_semantics W Id Id Frame Native.
  Variable release : list Id -> option Id -> W -> W -> Prop.
  Variable fallback : Id -> vector_args Id -> effect W Id Id.

  (* Acquired default values can outlive their source tuple. If
     releasing them calls out after invocation, preserve the original
     result and its pending error but retain the new world. *)
  Definition release_defaults (q : call_packet Id) := release (defaults (packet_args q)).
  Definition keyword_service f args : effect W Id Id := λ w,
    match selected_packet tm signature w f args with
    | Some q => cleanup release_defaults q (parameter_call report m q) w
    | None => fallback f args w
    end.

  Lemma known_packet w f args q :
    selected_packet tm signature w f args = Some q ->
    ∀ r u, keyword_service f args w r u <->
      ∃ mid, parameter_call report m q w r mid ∧ release_defaults q (pending r) mid u.
  Proof. intros H r u. by rewrite /keyword_service H. Qed.

  Lemma unknown_packet w f args :
    selected_packet tm signature w f args = None ->
    ∀ r u, keyword_service f args w r u <-> fallback f args w r u.
  Proof. intros H r u. by rewrite /keyword_service H. Qed.

  Lemma known_frame w f args q values unused :
    selected_packet tm signature w f args = Some q ->
    packet_plan q = Some (values,unused) ->
    ∀ r u, keyword_service f args w r u <->
      ∃ mid, call m f values w r mid ∧ release_defaults q (pending r) mid u.
  Proof.
    intros Hq Hplan r u. rewrite (known_packet _ _ _ _ Hq).
    apply selected_exact in Hq as [_ [<- _]].
    by setoid_rewrite (parameter_accepted report m _ _ _ Hplan).
  Qed.
End Invocation.
