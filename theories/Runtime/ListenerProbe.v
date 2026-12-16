From Stdlib Require Import ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Objects Result Weakrefs WeakStorage.

(* One registered observer. Its callback inspects the weak reference,
   finds neither a target nor a listener, and returns Python None. The
   job holds temporary references which are invisible in the weak heap. *)
Section Probe.
  Context `{Countable Id} {E : Type}.
  Variable hooks : weak_hooks Id E.
  Local Notation model := (stored_weak hooks).
  Local Notation cls := (weak_class hooks WeakRef).
  Local Notation empty := (WeakEntry WeakRef None None).
  Implicit Types (w : weak_world Id) (obj ref cb : Id).

  Definition take_listener obj w (out : api_result (list (Id * Id)) E) after :=
    ∃ ref cb, links w = <[ref := (WeakRef,obj)]> ∅ ∧
      inspect_weak w ref = Some (WeakEntry WeakRef None (Some cb)) ∧
      out = Returned [(ref,cb)] ∧ after = remove_listener w ref cls.

  Definition probe_listener cb ref w (out : api_result Id E) after :=
    is_callable hooks w cb ∧ inspect_weak w ref = Some empty ∧
    read_weak model AcquireTarget ref w (Returned None) w ∧
    live (weak_heap w) (none_id hooks) ∧ out = Returned (none_id hooks) ∧ after = w.

  Definition listener_cleanup : cleanup_model (weak_world Id) Id E :=
    {| weak := model; detach := take_listener; notify := probe_listener;
       drop_result := λ x w t,x = none_id hooks ∧ t = w;
       unraisable := λ _ _ _ _,False;
       release_roots := λ _ w t,t = w |}.

  Lemma clear_listener obj ref cb w :
    let after := remove_listener w ref cls in
    links w = <[ref := (WeakRef,obj)]> ∅ ->
    inspect_weak w ref = Some (WeakEntry WeakRef None (Some cb)) ->
    detached model obj after ->
    probe_listener cb ref after (Returned (none_id hooks)) after ->
    clear_weakrefs listener_cleanup obj w after.
  Proof.
    intros after Hlinks Hbefore Hdetached Hcb. split; last done.
    exists (Returned [(ref,cb)]),after. split; first by exists ref,cb.
    split; first done. exists after. split; last done.
    apply (Next _ _ _ _ _ _ (Returned (none_id hooks)) after after);
      try done; last by constructor.
    exists empty. split; [exact (proj1 (proj2 Hcb))|done].
  Qed.
End Probe.
