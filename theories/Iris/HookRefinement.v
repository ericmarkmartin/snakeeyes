From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram EffectRefinement Objects
  Text Codecs Modules ImportCache RelativeNames ImportLevel ImportHooks HookBody
  HookProgram HookRefinement.
From SnakeEyes.Iris Require Import Contract UnaryRefinement ImportHooks Ownership Loan ScalarLoan
  ObjectCall Publication RegisteredHook RegisteredReply PrivateReply HookRunner.

Section PrimitiveModel.
  Context {Σ : gFunctors} {W A O P E H B : Type}.
  Variable m : hooks W A O P E.
  Variable p : profile W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable bytes : B -> text -> iProp Σ.
  Local Notation q := (project m).
  Local Notation utf8 := (decode_call
    (codec_ops (module_ops (registry (resolution (engine m))))) UTF8 None).

  Theorem specialize_object entry :
    compatible p q ->
    unary_spec runtime receiver (import_name p) entry -∗ import_spec m runtime receiver entry.
  Proof.
    intros Hfits. apply (unary_refines runtime receiver (import_name p) (import_name q)).
    exact (name_refines p q Hfits).
  Qed.

  Theorem specialize_bytes decode entry :
    compatible p q -> (∀ raw,refines (decode raw) (utf8 raw)) ->
    unary_spec runtime bytes (import_bytes p decode) entry -∗ bytes_spec m runtime bytes entry.
  Proof.
    intros Hfits Hd.
    apply (unary_refines runtime bytes (import_bytes p decode) (import_bytes q utf8)).
    intros raw. exact (bytes_refines p q Hfits decode utf8 raw (Hd raw)).
  Qed.
End PrimitiveModel.

Section Registered.
  Context {S A P Hnd K V : Type}
    `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable m : hooks S A Id P Id.
  Variable c : callbacks S Id.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Variable denotes : V -> option K -> Prop.
  Variable owns : K -> Id -> iProp Σ.
  Variable give : binding Σ (api_result Id Id) V.
  Local Notation hold := (root γ).
  Local Notation runtime := (private_roots γ pool η).
  Local Notation utf8 := (decode_call
    (codec_ops (module_ops (registry (resolution (engine m))))) UTF8 None).

  Theorem export_object receive (resolve : binding Σ Hnd Id) :
    compatible (public c) (project m) -> supported c pool ->
    loan_spec runtime receive hold resolve -∗ publication_spec runtime hold denotes owns give -∗
    import_spec m runtime receive (owned_binding denotes owns
      (loan_binding resolve (publish_binding (entry c pool γ η) give))).
  Proof.
    iIntros (Hfits Hok) "Hr Hp".
    iApply (specialize_object m (public c) runtime receive _ Hfits).
    by iApply (publish c pool γ η receive resolve denotes owns give Hok with "Hr Hp").
  Qed.

  Theorem export_bytes decode receive (resolve : binding Σ Hnd text) :
    compatible (public c) (project m) -> supported c pool ->
    ready pool Some decode -> (∀ raw,refines (related (decode raw)) (utf8 raw)) ->
    loan_spec runtime receive scalar resolve -∗ publication_spec runtime hold denotes owns give -∗
    bytes_spec m runtime receive (owned_binding denotes owns
      (loan_binding resolve (publish_binding (HookRunner.bytes c pool γ η decode) give))).
  Proof.
    iIntros (Hfits Hok Hd Hlaw) "Hr Hp".
    iApply (specialize_bytes m (public c) runtime receive (λ raw,related (decode raw))
      _ Hfits Hlaw).
    iApply (publish_loan runtime receive scalar hold resolve denotes owns give
      _ (HookRunner.bytes c pool γ η decode) with "Hr Hp []").
    iApply (hidden_bytes c pool γ η decode Hok Hd).
  Qed.
End Registered.
