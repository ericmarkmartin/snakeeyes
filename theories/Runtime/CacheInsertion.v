From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Mutation Names Modules Codecs
  ImportCache CacheStatus ReturnOrDrop.

Section Addition.
  Context {W O P E : Type}.
  Variable m : cache W O P E.
  Local Notation ops := (module_ops m).
  Local Notation release := (release_value ops).
  Local Notation set d key obj :=
    (write_call (writes (names ops)) ItemWrite d key (Some obj)).

  Definition existing w obj := match modules ops w obj with Some _ => true | None => false end.

  (* Dispatch is based on the post-lookup world. The borrowed table
     used for construction is still the one chosen before lookup. *)
  Definition after_probe d name (hit : option O) : effect W O E := λ mid,
    match hit with
    | None => create m d name mid
    | Some x => match modules ops mid x with
                | Some _ => succeed x mid
                | None => chain (discard m x) (λ _, create m d name) mid
                end
    end.

  Lemma add_route name w :
    add_ref m name w = chain (probe m (table m w) name) (after_probe (table m w) name) w.
  Proof. done. Qed.

  Lemma set_result d name obj :
    insert m d name obj = return_or_drop release obj (set d name obj).
  Proof. done. Qed.

  (* The success result is strong even if a callback during the write
     removed the new entry again. There is no membership postcondition. *)
  Lemma inserted_at d key obj w after :
    effect_at (set d key obj) w (Returned tt) after ->
    effect_at (insert m d key obj) w (Returned obj) after.
  Proof.
    intros Hwrite r last. split.
    - intros (out & mid & H & Hrest). apply Hwrite in H as [-> ->]. done.
    - intros H. exists (Returned tt),after. split; last done. by apply Hwrite.
  Qed.

  Lemma rejected_at d key obj w e failed out after :
    effect_at (set d key obj) w (Raised e) failed ->
    insert m d key obj w out after <-> out = Raised e ∧ release obj (Some e) failed after.
  Proof.
    intros Hwrite. split.
    - intros (r & mid & H & Hrest). apply Hwrite in H as [-> ->]. done.
    - intros H. exists (Raised e),failed. split; last done. by apply Hwrite.
  Qed.

  Lemma reuse_at name obj w after data :
    effect_at (probe m (table m w) name) w (Returned (Some obj)) after ->
    modules ops after obj = Some data ->
    effect_at (add_ref m name) w (Returned obj) after.
  Proof.
    intros Hread Hmod out final. rewrite /add_ref (chain_at _ _ _ _ _ Hread) Hmod. done.
  Qed.

  Lemma absent_at name w mid out after :
    effect_at (probe m (table m w) name) w (Returned None) mid ->
    add_ref m name w out after <-> create m (table m w) name mid out after.
  Proof. intros Hread. by rewrite /add_ref (chain_at _ _ _ _ _ Hread). Qed.

  (* A nonmodule loses the extra lookup occurrence before constructing
     a new module. It may still be held by the mapping until assignment.
     The destination mapping was selected before the first lookup. *)
  Lemma discard_at name old w found ready out after :
    effect_at (probe m (table m w) name) w (Returned (Some old)) found ->
    modules ops found old = None ->
    (∀ final, release old None found final <-> final = ready) ->
    add_ref m name w out after <-> create m (table m w) name ready out after.
  Proof.
    intros Hread Hobj Hd. rewrite /add_ref (chain_at _ _ _ _ _ Hread) Hobj.
    have Hdrop : effect_at (discard m old) found (Returned tt) ready.
    { intros r mid. by rewrite /discard drop_success Hd. }
    by rewrite (chain_at _ _ _ _ _ Hdrop).
  Qed.

  Theorem replaced_at name old obj w found ready created after :
    effect_at (probe m (table m w) name) w (Returned (Some old)) found ->
    modules ops found old = None ->
    (∀ final, release old None found final <-> final = ready) ->
    effect_at (new_named ops name) ready (Returned obj) created ->
    effect_at (set (table m w) name obj) created (Returned tt) after ->
    effect_at (add_ref m name) w (Returned obj) after.
  Proof.
    intros Hread Hobj Hd Hnew Hwrite out final.
    rewrite (discard_at _ _ _ _ _ _ _ Hread Hobj Hd) /create (chain_at _ _ _ _ _ Hnew).
    by apply (inserted_at _ _ _ _ _ Hwrite).
  Qed.

  Lemma byte_name_at strong bytes w name decoded answer last after :
    effect_at (decode_call (codec_ops ops) UTF8 None bytes) w (Returned name) decoded ->
    effect_at (if strong then add_ref m name else add_module m name) decoded answer last ->
    (∀ final, release name (pending answer) last final <-> final = after) ->
    effect_at (add_bytes m strong bytes) w answer after.
  Proof.
    intros Hname Hcall Hd. apply (chain_success_at _ _ _ _ _ _ _ Hname).
    exact (cleanup_at _ _ _ _ _ _ _ Hcall Hd).
  Qed.
End Addition.
