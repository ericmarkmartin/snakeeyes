From Stdlib Require Import PeanoNat ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Text Codecs
  FrameScopes Evaluation EvaluatorFields Compilation CompilerStages CodeCertificate
  CompilerModes CompilerAgreement CompilerSurface CompilerScene CompilerTrace.

Definition chars s x := if Nat.eqb x path_id then active s else None.
Definition stored s x := if Nat.eqb x code_id then issued s else None.
Definition name s x := option_map spelling (stored s x).
Definition layout s x := option_map (λ _,Shape 0 0) (stored s x).

Lemma read_name raw s path t :
  read raw s = (Returned path,t) ->
  ∃ value, path = path_id ∧ decoded raw = Some value ∧ active t = Some value.
Proof.
  unfold read. destruct (decoded raw) as [value|],(problem s); try discriminate;
    intros [= <- <-]; by exists value.
Qed.

Lemma generated kind tree s value code t :
  active s = Some value -> generate kind tree s = (Returned code,t) ->
  code = code_id ∧ issued t = Some (Artifact kind tree value).
Proof.
  intros H. unfold generate. rewrite H. destruct (problem s);
    try discriminate; by intros [= <- <-].
Qed.

(* This certificate uses only the compiler-visible state. A caller
   adding an evaluator or embedding the compiler into a larger world
   can transport it without fabricating an unrelated interpreter. *)
Local Notation entries k := (CompilerProgram.public (CompilerModes.select services (Some k))).
Definition metadata u path co t :=
  layout t co = Some (Shape 0 0) ∧
  ∃ value,(chars u path = Some value ∧ valid_text value) ∧ name t co = Some value.

(* The name is still the one obtained before reserve and audit,
   even though those callbacks updated the history. *)
Lemma emitted_metadata k : k ≠ Signature -> emission (entries k) metadata.
Proof.
  intros Hk a s path u opened audited tree parsed co t Hfile Ho Ha Hr He.
  have Hread : read a.2 s = (Returned path,u).
  { destruct Hfile as [Hx Hu]. rewrite Hx Hu. apply surjective_pairing. }
  apply read_name in Hread as (value & -> & Hvalue & Hname).
  have Hactive : active parsed = Some value.
  { destruct Ho as [_ ->]. destruct Ha as [_ ->]. destruct Hr as [_ ->].
    exact Hname. }
  have Hemit : generate k tree parsed = (Returned co,t).
  { destruct He as [Hx Ht]. rewrite Hx Ht.
    destruct k; last done. all: apply surjective_pairing. }
  apply (generated _ _ _ _ _ _ Hactive) in Hemit as [-> Hcode].
  split.
  - change (layout t code_id = Some (Shape 0 0)).
    by rewrite /layout /stored Hcode.
  - exists value. split.
    + split; [exact Hname|exact (decoded_valid _ _ Hvalue)].
    + change (name t code_id = Some value). by rewrite /name /stored Hcode.
Qed.

Lemma certified_metadata k : k ≠ Signature -> fields (entries k) metadata.
Proof.
  intros Hk. apply fields_after_release; first by apply emitted_metadata.
  - intros u path co t v Hcert ->. exact Hcert.
  - intros u path co v w [Hl (value & Hview & Hname)] ->.
    destruct Hview as [Hx Hv]. change (chars u path = Some value) in Hx.
    unfold chars in Hx. destruct (Nat.eqb path path_id) eqn:H; last discriminate.
    apply Nat.eqb_eq in H. subst path.
    split; first exact Hl. exists value. split; last exact Hname. by split.
Qed.

Section Fixture.
  Context {A : Type}.
  Variable host : evaluator scene A nat nat.
  Definition engine := adapt host layout (released remove).
  Definition interface := model services engine chars name id.
  Local Notation calls k := (CompilerProgram.public (CompilerModes.select services (Some k))).
  Local Notation cert := (certificate interface).

  Lemma surface : matches services engine chars id.
  Proof.
    constructor; [|done|done|done]. intros raw s path t H.
    apply read_name in H as (value & -> & Hv & Hmem).
    exists value. split; [exact Hmem|exact (decoded_valid _ _ Hv)].
  Qed.

  Lemma emitted k : k ≠ Signature -> emission (calls k) cert.
  Proof. exact (emitted_metadata k). Qed.

  Lemma certified_code : certified services engine chars name id.
  Proof. exact certified_metadata. Qed.

  Theorem stages_ok : stages services interface.
  Proof. exact (agreement _ _ _ _ _ surface certified_code). Qed.

  Theorem compilation k out t :
    Compilation.compile interface (raw k) (file_bytes k) (request k) (begin k) out t ↔
    out = outcome k ∧ t = final k.
  Proof.
    have H := CompilerSurface.exact _ _ _ _ _ surface (request k) (arguments k)
      certified_code (begin k) out t. by rewrite recorded in H.
  Qed.
End Fixture.
