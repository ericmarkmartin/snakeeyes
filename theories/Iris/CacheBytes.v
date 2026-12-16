From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs Modules Weakrefs
  ImportCache CacheBorrow CacheBytes.
From SnakeEyes.Iris Require Import Contract Reference ObjectCall Publication Loan ScalarLoan
  LengthConversion BorrowExport DecodedLoan ImportCache CacheBorrow.

Section Bytes.
  Context {Σ : gFunctors} {W O P E : Type}.
  Variable m : cache W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable buffer : text -> iProp Σ.
  Local Notation ops := (module_ops m).
  Local Notation release := (release_value ops).
  Local Notation result := (api_result O E).

  Variable decode : binding Σ text result.
  Variable strong : binding Σ O result.
  Variable drop : binding Σ O unit.
  Local Notation drop_spec := (drop_value_spec runtime hold release drop).
  Definition decode_spec :=
    loan_operation runtime buffer hold (decode_call (codec_ops ops) UTF8 None) decode.
  Definition strong_spec := loan_operation runtime hold hold (add_ref m) strong.

  Lemma implement_ref :
    decode_spec -∗ strong_spec -∗ drop_spec -∗
    loan_operation runtime buffer hold (add_bytes m true) (decoded decode strong drop).
  Proof.
    exact (decoded_loan runtime buffer hold hold decode strong drop
      (decode_call (codec_ops ops) UTF8 None) (add_ref m) release).
  Qed.

  Context {B H V : Type}.
  Variable name : B -> text -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable resolve : binding Σ B text.
  Variable publish : binding Σ result V.

  (* The published occurrence is held across the name drop, even if
     the module no longer appears in the cache. *)
  Theorem export_ref owns :
    loan_spec runtime name buffer resolve -∗
    publication_spec runtime hold denotes owns publish -∗
    decode_spec -∗ strong_spec -∗ drop_spec -∗
    ref_spec m runtime name
      (owned_binding denotes owns (through_decode decode strong drop resolve publish)).
  Proof.
    iIntros "Hr Hp Hd Hs Hdrop".
    iApply (publish_loan runtime name buffer hold resolve denotes owns publish
      (add_bytes m true) (decoded decode strong drop) with "Hr Hp").
    by iApply (implement_ref with "Hd Hs Hdrop").
  Qed.

  Variable make : binding Σ O result.
  Variable inspect : binding Σ O (api_result (option O) E).
  Variable refuse : binding Σ unit result.
  Local Notation borrow := (add make inspect drop refuse strong).

  Lemma implement_bytes :
    tracks m -> decode_spec -∗ strong_spec -∗ make_spec m runtime hold make -∗
    inspect_spec m runtime hold inspect -∗ drop_spec -∗ refuse_spec m runtime refuse -∗
    loan_operation runtime buffer scalar (add_bytes m false) (decoded decode borrow drop).
  Proof.
    iIntros (Htrack) "Hd Hs Hmake Hread #Hdrop Herr".
    iApply (decoded_loan runtime buffer hold scalar decode borrow drop
      (decode_call (codec_ops ops) UTF8 None) (add_module m) release
      with "Hd [Hs Hmake Hread Herr] Hdrop").
    by iApply (implement_add m runtime hold make inspect drop refuse strong Htrack
      with "Hs Hmake Hread Hdrop Herr").
  Qed.

  Variable live : W -> O -> Prop.
  Variable address : W -> O -> H.

  (* The borrow is published in the world after BOTH strong drops
     and after releasing the decoded name. *)
  Theorem export_bytes :
    tracks m -> retained m live -> safe_name_release m live ->
    loan_spec runtime name buffer resolve -∗
    borrow_publisher runtime live denotes address publish -∗
    decode_spec -∗ strong_spec -∗ make_spec m runtime hold make -∗
    inspect_spec m runtime hold inspect -∗ drop_spec -∗ refuse_spec m runtime refuse -∗
    bytes_spec m runtime denotes live address name
      (through_decode decode borrow drop resolve publish).
  Proof.
    iIntros (Htrack Hsafe Hname) "Hr Hp Hd Hs Hmake Hread Hdrop Herr".
    iApply (publish_borrow runtime name buffer live denotes address (add_bytes m false)
      resolve (decoded decode borrow drop) publish with "Hr [Hd Hs Hmake Hread Hdrop Herr] Hp").
    - intros bytes w obj after. by apply valid_bytes.
    - by iApply (implement_bytes Htrack with "Hd Hs Hmake Hread Hdrop Herr").
  Qed.
End Bytes.
