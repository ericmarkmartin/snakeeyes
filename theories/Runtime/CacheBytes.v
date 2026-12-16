From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text Codecs StatefulDecode
  UTF8Roundtrip Modules Mutation Names ImportCache CacheBorrow CacheInsertion.

Section Bytes.
  Context {W O P E : Type}.
  Variable m : cache W O P E.
  Local Notation ops := (module_ops m).
  Local Notation release := (release_value ops).
  Local Notation codec := (codec_ops ops).
  Local Notation decode := (decode_call codec UTF8 None).

  Definition by_name (strong : bool) := λ name, if strong then add_ref m name else add_module m name.

  Lemma completed strong bytes w x after :
    add_bytes m strong bytes w (Returned x) after ↔
    ∃ name decoded built, decode bytes w (Returned name) decoded ∧
      by_name strong name decoded (Returned x) built ∧ release name None built after.
  Proof.
    unfold add_bytes. rewrite chain_returned. split.
    - intros (name & decoded & Hname & built & Hcall & Hd). by exists name,decoded,built.
    - intros (name & decoded & built & Hname & Hcall & Hd).
      exists name,decoded. split; first done. by exists built.
  Qed.

  Lemma failed strong bytes w e after :
    add_bytes m strong bytes w (Raised e) after ↔
    decode bytes w (Raised e) after ∨
    ∃ name decoded built, decode bytes w (Returned name) decoded ∧
      by_name strong name decoded (Raised e) built ∧ release name (Some e) built after.
  Proof.
    unfold add_bytes. rewrite chain_raised. split.
    - intros [H|(name & decoded & Hname & built & Hcall & Hd)]; first by left.
      right. by exists name,decoded,built.
    - intros [H|(name & decoded & built & Hname & Hcall & Hd)]; first by left.
      right. exists name,decoded. split; first done. by exists built.
  Qed.

  (* The default error handler can be rebound. Only evidence about
     this world's handler allows one to exclude a replacement name. *)
  Lemma invalid_name strong bytes w out after :
    strict_handler codec w UTF8 None -> parse U8 Native false bytes = None ->
    add_bytes m strong bytes w out after ↔
      ∃ e, out = Raised e ∧ decode bytes w (Raised e) after.
  Proof.
    intros Hstrict Hbad. split.
    - intros ([name|e] & decoded & Hcall & Hrest).
      + destruct Hcall as [_ (s & Hs & Hrelation)].
        exfalso. apply (malformed_utf8 bytes Hbad).
        exists s. split; first exact (proj2 Hs). apply Hrelation. by left.
      + destruct Hrest as [-> ->]. by exists e.
    - intros (e & -> & Hcall). by exists (Raised e),after.
  Qed.

  (* A separate proof is needed because the decoded name is still
     owned by this wrapper when the inner API returns its borrow. *)
  Definition safe_name_release (live : W -> O -> Prop) :=
    ∀ bytes w name decoded obj built after,
      decode bytes w (Returned name) decoded ->
      add_module m name decoded (Returned obj) built ->
      live built obj -> release name None built after -> live after obj.

  Theorem valid_bytes live bytes w x after :
    tracks m -> retained m live -> safe_name_release live ->
    add_bytes m false bytes w (Returned x) after -> live after x.
  Proof.
    intros Htrack Hsafe Hname Hcall. apply completed in Hcall
      as (name & decoded & built & Hdec & Hadd & Hd).
    exact (Hname _ _ _ _ _ _ _ Hdec Hadd
      (valid_add m live name decoded x built Htrack Hsafe Hadd) Hd).
  Qed.

  (* A failed assignment releases the fresh module before the decoded
     name. Both cleanup operations run with the same pending error. *)
  Theorem assignment_failed strong bytes key old obj w before found ready created failed_at
      e out after :
    effect_at (decode bytes) w (Returned key) before ->
    effect_at (probe m (table m before) key) before (Returned (Some old)) found ->
    modules ops found old = None ->
    (∀ last, release old None found last ↔ last = ready) ->
    effect_at (new_named ops key) ready (Returned obj) created ->
    effect_at (write_call (writes (names ops)) ItemWrite (table m before) key (Some obj))
      created (Raised e) failed_at ->
    add_bytes m strong bytes w out after ↔
      out = Raised e ∧ ∃ dropped, release obj (Some e) failed_at dropped ∧
        release key (Some e) dropped after.
  Proof.
    intros Hname Hread Hforeign Hdrop Hnew Hwrite.
    have Href : ∀ r last, add_ref m key before r last ↔
      r = Raised e ∧ release obj (Some e) failed_at last.
    { intros r last. rewrite (discard_at _ _ _ _ _ _ _ _ Hread Hforeign Hdrop)
        /create (chain_at _ _ _ _ _ Hnew). by apply (rejected_at _ _ _ _ _ _ _ _ _ Hwrite). }
    have Hinner : ∀ r last, by_name strong key before r last ↔
      r = Raised e ∧ release obj (Some e) failed_at last.
    { destruct strong; first exact Href. intros r last. split.
      - intros (v & mid & Hrun & Hrest). apply Href in Hrun as [-> Hd].
        by destruct Hrest as [-> ->].
      - intros [-> Hd]. exists (Raised e),last. split; last done. by apply Href. }
    rewrite /add_bytes (chain_at _ _ _ _ _ Hname). split.
    - intros (mid & Hrun & Hd).
      apply Hinner in Hrun as [-> Hmod]. split; first done. by exists mid.
    - intros [-> (mid & Hmod & Hd)]. exists mid. split; last done.
      by apply Hinner.
  Qed.
End Bytes.
