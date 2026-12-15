From Stdlib Require Import List Bool ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed BuildPlan Audit.

(* PySys_Audit forbids N, including inside groups. CPython checks the
   byte itself, so N& is excluded even though a builder would treat it
   as a converter. No conversion runs on the disabled path. *)
Definition allowed (s : text) := 78%Z ∉ s.
Definition nonempty {A} (p : plan A) :=
  match p with EndPlan => false | _ => true end.

Section Audit.
  Context {W O C E : Type}.
  Variable m : audit_model W O C E.
  Variable pack : list O -> effect W O E.
  Local Notation result := (api_result unit E).
  Local Notation task := (effect W O E).

  Definition prepare (has_args : bool) (build : task) :=
    if has_args then chain build (wrap m pack) else empty_args m.
  Definition run event has_args build := audit m event (prepare has_args build).
  Definition used has_args w := enabled m w && has_args.

  Lemma skipped event has_args build saved w out after :
    enabled m w = false ->
    run event has_args build saved w out after <->
      out = Returned tt /\ after = w.
  Proof. intros H. by rewrite /run /audit H. Qed.

  Lemma no_args event build saved :
    run event false build saved = empty m event saved.
  Proof. done. Qed.

  Lemma existing build w x mid xs :
    build w (Returned x) mid -> contents (tuple_ops m) TuplePayload mid x = Some xs ->
    prepare true build w (Returned x) mid.
  Proof.
    intros Hb Ht. exists (Returned x),mid. split; first done.
    by rewrite /wrap Ht.
  Qed.

  Lemma prepare_success build w args after :
    prepare true build w (Returned args) after <->
    exists x mid, build w (Returned x) mid /\
      match contents (tuple_ops m) TuplePayload mid x with
      | Some _ => args = x /\ after = mid
      | None => exists installed, packed m pack [x] mid (Returned args) installed /\
          release m x None installed after
      end.
  Proof.
    rewrite /prepare chain_returned. split; intros (x & mid & H & Hs);
      exists x,mid; split; try done; unfold wrap in *; cbn beta in *;
      destruct (contents (tuple_ops m) TuplePayload mid x); try done;
      unfold succeed in *; intuition congruence.
  Qed.

  Lemma equivalent event (left right : task) saved w out after :
    (forall r mid, left w r mid <-> right w r mid) ->
    audit m event left saved w out after <-> audit m event right saved w out after.
  Proof.
    intros H. unfold audit. destruct (enabled m w); last done.
    split; intros (mid & (r & ready & Hbuild & Hnext) & Hdone); exists mid;
      split; try done; exists r,ready; split; try done; by apply H.
  Qed.

  Lemma object_equiv event null_error item saved w out after :
    run event true
      (match item with Some obj => succeed obj | None => reject null_error end)
      saved w out after <->
    single m pack null_error event item saved w out after.
  Proof.
    apply equivalent. intros r mid. destruct item as [obj|].
    - split.
      + by intros (result & ready & [-> ->] & H).
      + intros H. by exists (Returned obj),w.
    - split.
      + by intros (result & ready & (e & -> & He) & -> & ->); exists e.
      + intros (e & -> & He). exists (Raised e),mid. split; last done. by exists e.
  Qed.

  (* A failing converter inhibits every hook. The final world can
     still include the release of the detached exception. *)
  Theorem refused event build saved w out after :
    enabled m w = true ->
    (forall x mid, ~ build w (Returned x) mid) ->
    run event true build saved w out after <->
    exists e mid, build w (Raised e) mid /\ out = Raised e /\
      match saved with
      | None => after = mid
      | Some old => release_saved m old e mid after
      end.
  Proof.
    intros Hon Hfail. rewrite /run /audit Hon. split.
    - intros (last & (r & next & (got & mid & Hb & Hprep) & Hnotify) & Hend).
      destruct got as [x|e]; first by exfalso; apply (Hfail x mid).
      destruct Hprep as [-> ->]. destruct Hnotify as [-> ->]. by exists e,mid.
    - intros (e & mid & Hb & -> & Hend). exists mid. split; last done.
      exists (Raised e),mid. split; last done. by exists (Raised e),mid.
  Qed.
End Audit.

Lemma nonempty_transform {A B} (f : A -> B) p :
  nonempty (transform f p) = nonempty p.
Proof. by destruct p. Qed.
