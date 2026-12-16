From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs Modules ImportCache RelativeNames
  ImportLevel ImportHooks HookBody.
From SnakeEyes.Iris Require Import Contract Loan ScalarLoan Publication ObjectCall
  ImportHooks DecodedLoan LengthConversion Realization HookBody.

Section Decoding.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable p : profile W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable b : entries Σ O E.
  Variable convert : binding Σ text (api_result O E).
  Local Notation drop := (dispose _ _ _ b).

  Definition bytes_entry := decoded convert (entry b) drop.

  Theorem implement_bytes decode :
    primitives p runtime hold b -∗
    loan_operation runtime scalar hold decode convert -∗
    loan_operation runtime scalar hold (import_bytes p decode) bytes_entry.
  Proof.
    iIntros "#Hops Hconvert".
    iPoseProof "Hops" as "Hcopy".
    iDestruct "Hcopy" as "(_ & _ & _ & _ & _ & _ & #Hdrop)".
    iApply (decoded_loan runtime scalar hold hold convert (entry b) drop
      decode (import_name p) (release p) with "Hconvert [] Hdrop").
    by iApply (implement_entry with "Hops").
  Qed.

  Lemma realize_bytes :
    realizable_entries b -> realizable convert -> realizable bytes_entry.
  Proof.
    intros Hops Hconvert. have Hentry := realize_entry b Hops.
    destruct Hops as (_ & _ & _ & _ & _ & _ & Hdrop). by apply realize_decoded.
  Qed.
End Decoding.

Section Interface.
  Context {Σ : gFunctors} {W A O P E H K V : Type}.
  Variable m : hooks W A O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable b : entries Σ O E.
  Variable denotes : V -> option K -> Prop.
  Variable owns : K -> O -> iProp Σ.
  Variable give : binding Σ (api_result O E) V.
  Local Notation p := (project m).
  Local Notation decode := (decode_call
    (codec_ops (module_ops (registry (resolution (engine m))))) UTF8 None).

  Theorem publish_object receive (resolve : binding Σ H O) :
    primitives p runtime hold b -∗
    loan_spec runtime receive hold resolve -∗
    publication_spec runtime hold denotes owns give -∗
    import_spec m runtime receive
      (owned_binding denotes owns (loan_binding resolve (publish_binding (entry b) give))).
  Proof.
    iIntros "#Hops Hresolve Hgive".
    iApply (publish_loan runtime receive hold hold resolve denotes owns give
      (import_name p) (entry b) with "Hresolve Hgive []").
    by iApply (implement_entry with "Hops").
  Qed.

  Theorem publish_bytes receive (resolve : binding Σ H text) (convert : binding Σ text (api_result O E)) :
    primitives p runtime hold b -∗
    loan_operation runtime scalar hold decode convert -∗
    loan_spec runtime receive scalar resolve -∗
    publication_spec runtime hold denotes owns give -∗
    bytes_spec m runtime receive
      (owned_binding denotes owns (loan_binding resolve (publish_binding (bytes_entry b convert) give))).
  Proof.
    iIntros "#Hops #Hconvert Hresolve Hgive".
    iApply (publish_loan runtime receive scalar hold resolve denotes owns give
      (import_bytes p decode) (bytes_entry b convert) with "Hresolve Hgive []").
    by iApply (implement_bytes with "Hops Hconvert").
  Qed.
End Interface.
