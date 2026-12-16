From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text Codecs Modules
  Names Dictionary Mutation ImportCache CacheProgram CacheProfile.

(* Executable strong-insertion profile. The mapping is lent by the
   interpreter, so a query registers a possible value but no table
   root. This profile is for add_ref and add_bytes true only. *)
Record builder (S Id : Type) := {
  callbacks : program S Id;
  module_dict : S -> Id -> option Id;
  named_dict : S -> Id -> option Id;
  allocate : Id -> S -> api_result Id Id * S;
  assign : Id * Id * Id -> S -> api_result unit Id * S;
  translate : text -> S -> api_result Id Id * S;
  chars : S -> Id -> option text;
  strict : S -> bool
}.
Arguments callbacks {S Id} _.
Arguments module_dict {S Id} _.
Arguments named_dict {S Id} _.
Arguments allocate {S Id} _.
Arguments assign {S Id} _.
Arguments translate {S Id} _.
Arguments chars {S Id} _.
Arguments strict {S Id} _.

Section Builder.
  Context {S : Type} `{Countable Id}.
  Variable b : builder S Id.
  Local Notation p := (callbacks b).
  Local Notation W := (world S Id).

  Definition query_result direct := observe id (query p direct) (λ _,None).
  Definition created := observe Some (allocate b) (λ _,None).
  Definition assigned := observe (λ _,None) (assign b) (λ _,None).
  Definition decoded := observe Some (translate b) (λ _,None).

  Definition setter : write_model W Id Id := {|
    is_unicode := λ w x, is_Some (chars b w.1 x);
    is_dictionary := λ w d, exact p w.1 d = true;
    write_slots := λ _ _ slot, match slot with AssignSubscript => true | _ => false end;
    write_effect := λ route d name value, match route,value with
      | MappingSlot, Some obj => assigned (d,name,obj)
      | _, _ => λ _ _ _, False
      end
  |}.

  Definition ns := fields_for (lookup_for p (query_result false))
    (dict_for (λ w d, exact p w.1 d = true) (query_result true)) setter.

  Definition codec := codecs_for (λ w, chars b w.1)
    (λ w _ _, strict b w.1 = true)
    (λ encoding errors, match encoding,errors with
      | UTF8,None => decoded
      | _,_ => λ _ _ _ _, False
      end).

  Definition contents (w : W) obj : option (module_data Id unit) :=
    match module_dict b w.1 obj with
    | Some d => Some (ModuleData d None None)
    | None => None
    end.

  Definition entries (w : W) d :=
    match named_dict b w.1 d with
    | Some name => Some (λ f, match f with
        | ModuleName => Some name
        | ModuleFile => None
        | _ => Some (null_object p)
        end)
    | None => None
    end.

  Definition ops := modules_for p ns codec contents entries created.
  Definition insertion := cache_for p ops.

  (* Allocation must establish the actual initial module fields in
     the callback state. Merely returning an object id is insufficient. *)
  Definition initializes :=
    ∀ name s x next, allocate b name s = (Returned x,next) ->
      ∃ d, module_dict b next x = Some d ∧ exact p next d = true ∧
        named_dict b next d = Some name.

  Definition decodes :=
    ∀ bytes s x next, translate b bytes s = (Returned x,next) ->
      ∃ value, chars b next x = Some value ∧ valid_text value ∧
        (strict b s = true ∨ decodable UTF8 bytes -> encoding_matches UTF8 value bytes).

  Lemma construct_exact name w out after :
    initializes -> new_named ops name w out after ↔ created name w out after.
  Proof.
    intros Hinit. split; first by intros [Hstep _].
    intros Hstep. split; first done. destruct out as [x|e]; last done.
    rewrite /created /observe /reply in Hstep.
    destruct (allocate b name w.1) as [[y|e] s] eqn:Ha; last discriminate.
    injection Hstep as -> ->. destruct (Hinit name w.1 y s Ha) as (d & Hobj & Hdict & Hname).
    exists d. split.
    - change (contents (s,register w.2 (Some y)) y = Some (ModuleData d None None)).
      by rewrite /contents /= Hobj.
    - split; first exact Hdict.
      change (entries (s,register w.2 (Some y)) d = Some (initial_fields ops name)).
      by rewrite /entries /= Hname.
  Qed.

  Lemma assign_exact d name obj w out after :
    write_call (writes (names ops)) ItemWrite d name (Some obj) w out after ↔
      assigned (d,name,obj) w out after.
  Proof.
    split; first by intros [Hstep _]. intros Hstep. split; first done.
    destruct out; [by intros [=]|done].
  Qed.

  Lemma decode_exact bytes w out after :
    decodes -> decode_call codec UTF8 None bytes w out after ↔ decoded bytes w out after.
  Proof.
    intros Hdecode. split; first by intros [Hstep _].
    intros Hstep. split; first done. destruct out as [x|e]; last done.
    rewrite /decoded /observe /reply in Hstep.
    destruct (translate b bytes w.1) as [[y|e] s] eqn:Ht; last discriminate.
    injection Hstep as -> ->.
    destruct (Hdecode bytes w.1 y s Ht) as (value & Hchars & Hvalid & Hrelation).
    exists value. split; [by split|done].
  Qed.
End Builder.
