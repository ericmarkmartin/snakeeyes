From Stdlib Require Import ZArith Bool List Lia.
From SnakeEyes.Runtime Require Import Result Effects Calls Modules.
Import ListNotations.
Local Open Scope Z_scope.

(* Extra data for a negative basicsize request. Keep the target alignment
   a parameter so a binding can supply the actual ABI. *)
Record extension := Extension {
  base_size : Z;
  requested : Z;
  base_valid : 0 <= base_size;
  requested_valid : 0 < requested
}.

Definition padded alignment n := (n + (alignment - 1)) / alignment * alignment.
Definition data_offset alignment ext := padded alignment (base_size ext).
Definition data_size alignment ext := padded alignment (requested ext).
Definition extended_size alignment ext := data_offset alignment ext + data_size alignment ext.

Lemma padded_bounds alignment n :
  0 < alignment -> n <= padded alignment n < n + alignment.
Proof.
  intros Ha. unfold padded. pose proof (Z.div_mod (n + (alignment - 1)) alignment ltac:(lia)).
  pose proof (Z.mod_pos_bound (n + (alignment - 1)) alignment Ha). nia.
Qed.

Lemma data_contains alignment ext i :
  0 < alignment -> 0 <= i < requested ext ->
  base_size ext <= data_offset alignment ext + i < extended_size alignment ext.
Proof.
  intros Ha Hi. unfold extended_size, data_offset, data_size.
  pose proof (padded_bounds alignment (base_size ext) Ha).
  pose proof (padded_bounds alignment (requested ext) Ha). lia.
Qed.

Inductive type_problem := StaticType | NoModule | NoMatchingDefinition | InvalidSlot.
Inductive search (P : Type) := Direct | ByDefinition (def : P).
Arguments Direct {P}.
Arguments ByDefinition {P} _.

Record type_model (W O P E : Type) := {
  calls : call_model W O E;
  registry : module_model W O P E;
  ready : W -> O -> Prop;
  heap_type : W -> O -> bool;
  associated : W -> O -> option O;
  mro_tail : W -> O -> list O;
  same_ptr : forall p q : P, {p = q} + {p <> q};
  slots : W -> O -> Z -> option P;
  reserved : W -> O -> option extension;
  fail : type_problem -> O -> W -> E -> W -> Prop;
  version : W -> O -> Z;
  mutable_type : W -> O -> Prop;
  notify : O -> W -> W -> Prop;
  stable_subclasses : W -> O -> Prop;
  cache_clear : W -> W -> Prop;
  cache_empty : W -> Prop;
  next_version : W -> Z
}.
Arguments calls {W O P E} _.
Arguments registry {W O P E} _.
Arguments ready {W O P E} _.
Arguments heap_type {W O P E} _.
Arguments associated {W O P E} _.
Arguments mro_tail {W O P E} _.
Arguments same_ptr {W O P E} _.
Arguments slots {W O P E} _.
Arguments reserved {W O P E} _.
Arguments fail {W O P E} _.
Arguments version {W O P E} _.
Arguments mutable_type {W O P E} _.
Arguments notify {W O P E} _.
Arguments stable_subclasses {W O P E} _.
Arguments cache_clear {W O P E} _.
Arguments cache_empty {W O P E} _.
Arguments next_version {W O P E} _.

Section Queries.
  Context {W O P E : Type}.
  Variable model : type_model W O P E.

  Definition usable w cls := is_type (calls model) w cls /\ ready model w cls.

  Definition type_slot last cls i : effect W (option P) E :=
    fun w => if (1 <=? i) && (i <=? last) then succeed (slots model w cls i) w
             else reject (fail model InvalidSlot cls) w.

  Lemma empty_slot last cls i w out after :
    1 <= i <= last -> slots model w cls i = None -> type_slot last cls i w out after ->
    out = Returned None /\ after = w.
  Proof.
    intros [Hmin Hmax] Hslot. unfold type_slot.
    rewrite (proj2 (Z.leb_le _ _) Hmin), (proj2 (Z.leb_le _ _) Hmax), Hslot. auto.
  Qed.

  Definition origin w cls :=
    if heap_type model w cls then associated model w cls else None.

  Definition matches w def cls :=
    match origin w cls with
    | None => None
    | Some m =>
        match modules (registry model) w m with
        | None => None
        | Some d =>
            match definition d with
            | None => None
            | Some addr => if same_ptr model addr def then Some m else None
            end
        end
    end.

  (* The caller supplies a ready class and its effective MRO. Check the
     class itself before looking for the first match in that order. *)
  Fixpoint first_match w def order :=
    match order with
    | [] => None
    | cls :: rest =>
        match matches w def cls with Some m => Some m | None => first_match w def rest end
    end.

  Lemma first_in_order w def before cls rest m :
    Forall (fun c => matches w def c = None) before -> matches w def cls = Some m ->
    first_match w def (before ++ cls :: rest) = Some m.
  Proof.
    intros Hbefore Hm. induction Hbefore as [|c xs Hc _ IH]; simpl.
    - now rewrite Hm.
    - now rewrite Hc.
  Qed.

  Lemma matching_module w def order m :
    first_match w def order = Some m ->
    exists cls d, In cls order /\ origin w cls = Some m /\
      modules (registry model) w m = Some d /\ definition d = Some def.
  Proof.
    induction order as [|cls rest IH]; simpl; [discriminate|].
    destruct (matches w def cls) as [v|] eqn:H.
    - intros He. injection He as ->. unfold matches in H.
      destruct (origin w cls) as [x|] eqn:Ho; [|discriminate].
      destruct (modules (registry model) w x) as [d|] eqn:Hd; [|discriminate].
      destruct (definition d) as [addr|] eqn:Ha; [|discriminate].
      destruct (same_ptr model addr def); [|discriminate].
      injection H as ->. subst. exists cls, d. auto.
    - intros Hm. destruct (IH Hm) as (c & d & Hc & Hrest). exists c, d. auto.
  Qed.

  Definition find_module how cls w :=
    match how with
    | Direct => origin w cls
    | ByDefinition def =>
        if heap_type model w cls
        then first_match w def (cls :: mro_tail model w cls) else None
    end.

  Definition type_module how cls : effect W O E :=
    fun w =>
      match find_module how cls w with
      | Some m => succeed m w
      | None => reject (fail model
          (match how with Direct => if heap_type model w cls then NoModule else StaticType
                          | ByDefinition _ => NoMatchingDefinition end) cls) w
      end.

  Lemma module_found how cls w m out after :
    find_module how cls w = Some m -> type_module how cls w out after ->
    out = Returned m /\ after = w.
  Proof. intros H. unfold type_module. rewrite H. auto. Qed.

  Definition type_state cls : effect W (option P) E :=
    chain (type_module Direct cls) (fun m w out after =>
      exists d, modules (registry model) w m = Some d /\ succeed (state d) w out after).

  Lemma stateless cls m w d out after :
    origin w cls = Some m -> modules (registry model) w m = Some d -> state d = None ->
    type_state cls w out after -> out = Returned None /\ after = w.
  Proof.
    intros Hm Hd Hstate (first & mid & Hfind & Hnext).
    destruct (module_found Direct cls w m first mid Hm Hfind) as [-> ->].
    destruct Hnext as (d' & Hd' & H). rewrite Hd in Hd'. injection Hd' as <-.
    rewrite Hstate in H. exact H.
  Qed.

  Definition extended_instance w x cls ext :=
    usable w cls /\ reserved model w cls = Some ext /\
    subtype (calls model) w (actual_type (calls model) w x) cls = true.

  (* A zero tag already excludes all valid cached subclass entries.
     Watchers can run on the other path. Only project the whole subtree
     when its membership and invalidations are stable through notification. *)
  Definition modified cls w after :=
    if version model w cls =? 0 then after = w
    else notify model cls w after /\ version model after cls = 0 /\
      (stable_subclasses model w cls -> forall t,
        subtype (calls model) w t cls = true -> version model after t = 0).

  Lemma modified_twice cls w mid after :
    modified cls w mid -> modified cls mid after -> after = mid.
  Proof.
    unfold modified. destruct (version model w cls =? 0) eqn:Htag.
    - intros ->. now rewrite Htag.
    - intros [_ [Htag' _]]. now rewrite Htag', Z.eqb_refl.
  Qed.

  Definition clear_cache modulus w n after :=
    cache_clear model w after /\ cache_empty model after /\
    next_version model after = next_version model w /\
    n = (next_version model w - 1) mod modulus.
End Queries.
