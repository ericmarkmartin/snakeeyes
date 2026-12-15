From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Attributes Methods.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Stack.
From SnakeEyes.CPython Require Import SizeDispatch SequenceCheck GCType MethodDispatch
  MethodLookupFrame MethodFeature.

Section Lookup.
  Context `{!refinedcG Σ} {W A E : Type} `{Countable Id}.
  Variable model : method_model W Id A E.
  Variable key : list Z.

  Local Notation attrs := (method_attrs model).
  Local Notation find := (find_special attrs key).

  Definition raw_target (x d : Id) (unbound : bool) :=
    Target d (if unbound then Some x else None).

  Definition bound_result (out : api_result Id E) : api_result (method_target Id) E :=
    match out with Returned fn => Returned (Target fn None) | Raised e => Raised e end.

  Lemma lookup_plain x d w (unbound : bool) :
    find w x = Some d ->
    direct_target model d x w =
      (if unbound then Some (raw_target x d true) else None) ->
    (unbound = false -> getter (descriptor attrs w d) = None) ->
    lookup_step model key x w (Some (Returned (raw_target x d unbound))) w.
  Proof.
    intros Hfind Hdir Hplain. rewrite /lookup_step Hfind.
    eexists. split; first done. rewrite /prepare_target Hdir. destruct unbound; first done.
    exists (Returned d), w. rewrite /descriptor_value (Hplain eq_refl). done.
  Qed.

  Lemma lookup_getter x d w g out after :
    find w x = Some d -> direct_target model d x w = None ->
    getter (descriptor attrs w d) = Some g ->
    invoke_get attrs g d x w out after ->
    lookup_step model key x w (Some (bound_result out)) after.
  Proof.
    intros Hfind Hdir Hget Hcall. rewrite /lookup_step Hfind.
    eexists. split; first done. rewrite /prepare_target Hdir.
    exists out, after. rewrite /descriptor_value Hget. split; first done. by destruct out.
  Qed.

  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver descriptor_owned : loc -> Id -> iProp Σ.
  Variable target_owned : loc -> method_target Id -> iProp Σ.
  Variable locate : A -> addr.
  Variable env : lookup_symbols.
  Variable name : loc.

  Definition descriptor_ref (d : option Id) v : iProp Σ :=
    match d with
    | None => ⌜v = val_of_loc NULL_loc⌝%I
    | Some y => (∃ r, ⌜v = val_of_loc r⌝ ∗ loc_in_bounds r 0 ∗ descriptor_owned r y)%I
    end.

  (* _PyType_LookupRef searches the receiver's dynamic type. Its
     successful result already carries the descriptor reference. *)
  Definition search_entries : iProp Σ :=
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗
      ∃ owner, object_type p owner ∗
        (object_type p owner -∗ WP call_pair (ml_search env) owner name
          {{ v, descriptor_ref (find w x) v ∗ receiver p x ∗ runtime w None }}))%I.

  Definition descriptor_fields r d w t flags : iProp Σ :=
    (object_type r t ∗ collector_flags t flags ∗
      if feature flags method_descriptor_bit then emp
      else getter_word t (locate <$> getter (descriptor attrs w d)))%I.

  (* On this CPython path the direct plan must be a method descriptor
     using self. Class binding and other cases go through tp_descr_get. *)
  Definition descriptor_access : iProp Σ :=
    (□ ∀ p x r d w, ⌜find w x = Some d⌝ -∗ receiver p x -∗
      descriptor_owned r d -∗ runtime w None -∗
      ∃ t flags,
        ⌜direct_target model d x w =
          (if feature flags method_descriptor_bit then Some (raw_target x d true) else None)⌝ ∗
        descriptor_fields r d w t flags ∗
        (descriptor_fields r d w t flags -∗
          receiver p x ∗ descriptor_owned r d ∗ runtime w None))%I.

  Definition transfer_descriptor : iProp Σ :=
    (□ ∀ r d t, ⌜method_function t = d⌝ -∗ descriptor_owned r d -∗ target_owned r t)%I.

  Definition getter_result (out : api_result Id E) new : iProp Σ :=
    match out with
    | Returned fn => target_owned new (Target fn None)
    | Raised _ => ⌜new = NULL_loc⌝%I
    end.

  (* The model's getter effect spans the callback and the release of
     the temporary descriptor. The returned target, if any, is retained. *)
  Definition getter_entries : iProp Σ :=
    (□ ∀ p x r d w g, ⌜find w x = Some d⌝ -∗ ⌜direct_target model d x w = None⌝ -∗
      ⌜getter (descriptor attrs w d) = Some g⌝ -∗
      receiver p x -∗ descriptor_owned r d -∗ runtime w None -∗
      ∃ owner, object_type p owner ∗
        (object_type p owner -∗ WP call_three (fn_loc (locate g)) r (val_of_loc p) owner
          {{ v, ∃ new, ⌜v = val_of_loc new⌝ ∗
             WP call_ptr (ml_decref env) r {{ _, ∃ out after,
               ⌜invoke_get attrs g d x w out after⌝ ∗ getter_result out new ∗
               receiver p x ∗ runtime after (pending out) }} }}))%I.

  Definition descriptor_entries : iProp Σ :=
    (descriptor_access ∗ transfer_descriptor ∗ getter_entries)%I.

  Lemma plain_post p x r d u w (unbound : bool) :
    has_layout_loc u (it_layout i32) -> find w x = Some d ->
    direct_target model d x w = (if unbound then Some (raw_target x d true) else None) ->
    (unbound = false -> getter (descriptor attrs w d) = None) ->
    transfer_descriptor -∗ receiver p x -∗ descriptor_owned r d -∗ runtime w None -∗
    u ↦ i2v (bool_to_Z unbound) i32 -∗
    method_lookup_post model key runtime receiver target_owned p x w u (val_of_loc r).
  Proof.
    iIntros (Hu Hfind Hdir Hplain) "#Htransfer Hp Hr Hw Hu".
    iPoseProof ("Htransfer" $! r d (raw_target x d unbound) with "[] Hr") as "Htarget"; first done.
    iExists (Some (Returned (raw_target x d unbound))), w.
    iSplit; first by iPureIntro; apply lookup_plain.
    iFrame "Hp Hw". iExists r. destruct unbound; by iFrame.
  Qed.

  Lemma getter_post p x d g u w out after new :
    has_layout_loc u (it_layout i32) -> find w x = Some d ->
    direct_target model d x w = None -> getter (descriptor attrs w d) = Some g ->
    invoke_get attrs g d x w out after ->
    getter_result out new -∗ receiver p x -∗ runtime after (pending out) -∗
    u ↦ i2v 0 i32 -∗
    method_lookup_post model key runtime receiver target_owned p x w u (val_of_loc new).
  Proof.
    iIntros (Hu Hfind Hdir Hget Hcall) "Htarget Hp Hw Hu".
    iExists (Some (bound_result out)), after.
    iSplit; first by iPureIntro; eapply lookup_getter.
    iFrame "Hp". destruct out as [fn|e].
    - iFrame "Hw". iExists new. by iFrame.
    - iDestruct "Htarget" as %->. iFrame "Hw". iSplit; first done.
      by iApply (forget_int _ _ _ 0 with "Hu").
  Qed.
End Lookup.
