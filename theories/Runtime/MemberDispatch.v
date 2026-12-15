From Stdlib Require Import ssreflect.
From SnakeEyes.Runtime Require Import Result Effects DescriptorDefs Descriptors
  MemberType Members.

(* Instantiate the field operations of the descriptor protocol. In
   particular, the audit hook is outside the direct access primitive. *)
Section Dispatch.
  Context {W O D E Fn C : Type}.
  Variable dm : descriptor_model W O Fn C E.
  Variable m : member_model W O O D E.
  Hypothesis loads : load_field dm = get m.
  Hypothesis stores : store_field dm = set m.

  Lemma member_read x cls name d obj arg w :
    applies dm w obj cls = true ->
    bind dm x (Descriptor cls name (MemberDefinition d)) (Some obj) arg w =
    (if audit_read d then chain (audit dm obj (member_name d)) (fun _ => get m obj d)
     else get m obj d) w.
  Proof. intros Happlies. by rewrite /bind /= Happlies /read_instance loads. Qed.

  Lemma read_after_audit x cls name d obj arg w mid y strict :
    applies dm w obj cls = true -> audit_read d = true ->
    audit dm obj (member_name d) w (Returned tt) mid ->
    relative d = false -> layout d = Reference strict ->
    view m mid obj d = Some (ObjectField (Some y)) ->
    bind dm x (Descriptor cls name (MemberDefinition d)) (Some obj) arg w (Returned y) mid.
  Proof.
    intros Hok Ha Hstep Hrel Hkind Hview.
    rewrite (member_read _ _ _ _ _ _ _ Hok) Ha chain_returned.
    exists tt, mid. split; first done.
    by apply (read_reference _ _ _ _ _ _ _ _ Hrel Hkind Hview).
  Qed.

  Lemma member_write cls name d obj value w :
    applies dm w obj cls = true ->
    Descriptors.set dm (Descriptor cls name (MemberDefinition d)) obj value w = set m obj d value w.
  Proof. intros Hok. by rewrite /Descriptors.set /= Hok stores. Qed.

  Lemma member_replacement cls name d obj value w out after strict old :
    applies dm w obj cls = true -> relative d = false -> read_only d = false ->
    layout d = Reference strict -> view m w obj d = Some (ObjectField (Some old)) ->
    Descriptors.set dm (Descriptor cls name (MemberDefinition d)) obj value w out after ->
    out = Returned tt /\ exists mid, view m mid obj d = Some (ObjectField value) /\
      release m old None mid after.
  Proof.
    intros Hok Hrel Hro Hkind Hview. rewrite (member_write _ _ _ _ _ _ Hok).
    exact (replaced_before_release m obj d strict w old value out after Hrel Hro Hkind Hview).
  Qed.
End Dispatch.
