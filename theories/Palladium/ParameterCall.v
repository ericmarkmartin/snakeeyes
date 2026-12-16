From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Evaluation VectorArguments Interop.
From SnakeEyes.Palladium Require Import ParameterPlan.

(* The declaration and decoded key spellings are facts checked at
   entry, after the callable and all argument expressions have run. *)
Record call_packet (Id : Type) := Packet {
  packet_function : Id;
  packet_layout : parameter_layout;
  packet_args : parameters Id;
  packet_names : list text
}.
Arguments Packet {Id} _ _ _ _.
Arguments packet_function {Id} _.
Arguments packet_layout {Id} _.
Arguments packet_args {Id} _.
Arguments packet_names {Id} _.

Definition packet_plan {Id} (q : call_packet Id) :=
  argument_plan (packet_layout q) (packet_args q) (packet_names q).

Section Entry.
  Context {W Id : Type}.
  Implicit Types (q : call_packet Id).
  Variable tm : text_model W Id Id.
  Variable declaration : W -> Id -> parameter_layout -> list Id -> Prop.

  (* This profile has no keyword-only formals, closure cells or
     variadic parameters. The declaration ties the signature and
     default identities to the actual callee in this world. *)
  Definition packet_valid w q :=
    let l := packet_layout q in
    let p := packet_args q in
    declaration w (packet_function q) l (defaults p) ∧
    keyword_defaults p = None ∧ closure p = None ∧
    layout_valid l p (packet_names q) ∧ checked_keywords tm w p (packet_names q).

  Lemma packet_names_unique w f l p a b :
    packet_valid w (Packet f l p a) -> packet_valid w (Packet f l p b) -> a = b.
  Proof. intros (_ & _ & _ & _ & Ha) (_ & _ & _ & _ & Hb). by eapply checked_keywords_unique. Qed.

  Variable report : call_packet Id -> W -> Id -> W -> Prop.

  (* A rejected input invokes the error service before any body runs.
     The report may mutate the world or raise an allocation error. *)
  Definition prepare_packet q : effect W (Id * list Id) Id :=
    match packet_plan q with
    | Some (xs,_) => succeed (packet_function q,xs)
    | None => reject (report q)
    end.

  Lemma prepared_frame q w fn xs mid :
    prepare_packet q w (Returned (fn,xs)) mid <->
    fn = packet_function q ∧ mid = w ∧ ∃ spare, packet_plan q = Some (xs,spare).
  Proof.
    unfold prepare_packet. destruct (packet_plan q) as [[args rest]|].
    - unfold succeed. split.
      + intros [[= -> ->] ->]. split; first done. split; first done. by exists rest.
      + intros [-> [-> (spare & [= -> ->])]]. done.
    - split; [by intros (e & Hbad & _)|by intros [_ [_ [rest Hbad]]]].
  Qed.

  Context {Frame Native : Type}.
  Variable m : call_semantics W Id Id Frame Native.

  Definition parameter_call q := chain (prepare_packet q) (uncurry (call m)).

  Lemma parameter_accepted q xs spare :
    packet_plan q = Some (xs,spare) ->
    ∀ w r u, parameter_call q w r u <-> call m (packet_function q) xs w r u.
  Proof.
    intros Hplan w r u. rewrite /parameter_call /prepare_packet Hplan.
    split.
    - by intros (first & mid & [-> ->] & H).
    - intros H. by exists (Returned (packet_function q,xs)),w.
  Qed.

  Lemma parameter_rejected q :
    packet_plan q = None ->
    ∀ w r u, parameter_call q w r u <-> reject (report q) w r u.
  Proof.
    intros Hplan w r u. rewrite /parameter_call /prepare_packet Hplan.
    split.
    - intros (first & mid & (e & -> & H) & -> & ->). by exists e.
    - intros (e & -> & H). exists (Raised e),u. split; [by exists e|done].
  Qed.
End Entry.
