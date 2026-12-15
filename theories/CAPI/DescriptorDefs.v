From caesium Require Import proofmode.
From iris.base_logic.lib Require Import invariants.
From SnakeEyes.Runtime Require Import MethodDef DescriptorDefs.
From SnakeEyes.Iris Require Import StaticStorage.
From SnakeEyes.CAPI Require Import CString MethodDef.

Section Members.
  Context `{!refinedcG Σ}.
  Variable N : namespace.

  Definition member_fields (p : loc) (d : member_def) (q : Qp) :=
    (∃ name doc, ⌜p.2 ≠ 0⌝ ∗ loc_in_bounds p 40 ∗
      pointer p q name ∗ cstring_fraction name q (member_name d) ∗
      integer (p +ₗ 8) q i32 (member_type d) ∗
      integer (p +ₗ 16) q ssize_t (member_offset d) ∗
      integer (p +ₗ 24) q i32 (member_flags d) ∗
      pointer (p +ₗ 32) q doc ∗ optional_cstring_fraction (doc,q) (member_doc d))%I.

  Lemma member_split p d q :
    member_fields p d q -∗ member_fields p d (q/2) ∗ member_fields p d (q/2).
  Proof.
    iIntros "H". iDestruct "H" as (name doc Hok) "(#Hb & Hn & Hs & Ht & Ho & Hf & Hd & Hdoc)".
    iDestruct (pointer_split with "Hn") as "[Hn Hn']".
    iDestruct (string_split with "Hs") as "[Hs Hs']".
    iDestruct (integer_split with "Ht") as "[Ht Ht']".
    iDestruct (integer_split with "Ho") as "[Ho Ho']".
    iDestruct (integer_split with "Hf") as "[Hf Hf']".
    iDestruct (pointer_split with "Hd") as "[Hd Hd']".
    iDestruct (doc_split with "Hdoc") as "[Hdoc Hdoc']".
    iSplitL "Hn Hs Ht Ho Hf Hd Hdoc"; iExists name, doc; by iFrame "Hb ∗".
  Qed.

  Definition member_entry p d := pinned N (member_fields p d).

  Lemma read_member p d : member_entry p d ={⊤}=∗ ∃ q, ▷ member_fields p d q.
  Proof. apply (read_pinned N _ (member_split p d)). Qed.
End Members.

Definition optional_address {A} (addr : A -> loc) (x : option A) :=
  match x with None => NULL_loc | Some y => addr y end.
Definition valid_address {A} (addr : A -> loc) (x : option A) :=
  match x with None => True | Some y => (addr y).2 ≠ 0 end.

Section Descriptors.
  Context `{!refinedcG Σ} {Fn C : Type}.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable context : C -> loc.
  Variable method_code : method_def Fn -> iProp Σ.
  Variable callbacks : getset_def Fn C -> iProp Σ.

  Definition getset_fields (p : loc) (d : getset_def Fn C) (q : Qp) :=
    (∃ name doc,
      ⌜p.2 ≠ 0 ∧ valid_address address (read_code d) ∧ valid_address address (write_code d)
              ∧ valid_address context (closure d)⌝ ∗ loc_in_bounds p 40 ∗
      pointer p q name ∗ cstring_fraction name q (getset_name d) ∗
      pointer (p +ₗ 8) q (optional_address address (read_code d)) ∗
      pointer (p +ₗ 16) q (optional_address address (write_code d)) ∗
      pointer (p +ₗ 24) q doc ∗ optional_cstring_fraction (doc,q) (getset_doc d) ∗
      pointer (p +ₗ 32) q (optional_address context (closure d)))%I.

  Lemma getset_split p d q :
    getset_fields p d q -∗ getset_fields p d (q/2) ∗ getset_fields p d (q/2).
  Proof.
    iIntros "H". iDestruct "H" as (name doc Hok) "(#Hb & Hn & Hs & Hr & Hw & Hd & Hdoc & Hc)".
    iDestruct (pointer_split with "Hn") as "[Hn Hn']".
    iDestruct (string_split with "Hs") as "[Hs Hs']".
    iDestruct (pointer_split with "Hr") as "[Hr Hr']".
    iDestruct (pointer_split with "Hw") as "[Hw Hw']".
    iDestruct (pointer_split with "Hd") as "[Hd Hd']".
    iDestruct (doc_split with "Hdoc") as "[Hdoc Hdoc']".
    iDestruct (pointer_split with "Hc") as "[Hc Hc']".
    iSplitL "Hn Hs Hr Hw Hd Hdoc Hc"; iExists name, doc; by iFrame "Hb ∗".
  Qed.

  Definition getset_entry p d :=
    (pinned N (getset_fields p d) ∗ □ callbacks d)%I.

  Lemma read_getset p d :
    getset_entry p d ={⊤}=∗ ∃ q, ▷ getset_fields p d q ∗ callbacks d.
  Proof.
    iIntros "[#H #Hcode]".
    iMod (read_pinned _ _ (getset_split p d) with "H") as (q) "Hfields".
    iModIntro. iExists q. by iFrame.
  Qed.

  Definition definition_at (p : loc) (d : declaration Fn C) : iProp Σ :=
    match d with
    | MethodDefinition _ def => method_entry N address method_code p def
    | MemberDefinition def => member_entry N p def
    | GetSetDefinition def => getset_entry p def
    end.

  Global Instance definition_persistent p d : Persistent (definition_at p d).
  Proof. destruct d; simpl; apply _. Qed.
End Descriptors.
