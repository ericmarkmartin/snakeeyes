From caesium Require Import proofmode.
From iris.base_logic.lib Require Import invariants.
From SnakeEyes.Runtime Require Import MethodDef.
From SnakeEyes.Iris Require Import StaticStorage.
From SnakeEyes.CAPI Require Import CString.

(* The physical cells are separate so padding never has to be read. *)
Section Storage.
  Context `{!refinedcG Σ}.

  Definition pointer (p : loc) (q : Qp) (value : loc) :=
    (⌜has_layout_loc p void*⌝ ∗ p ↦{q} val_of_loc value)%I.
  Definition integer (p : loc) (q : Qp) it n :=
    (∃ v, ⌜has_layout_loc p (it_layout it) ∧ val_to_Z v it = Some n⌝ ∗ p ↦{q} v)%I.

  Lemma pointer_split p q v :
    pointer p q v -∗ pointer p (q/2) v ∗ pointer p (q/2) v.
  Proof. iIntros "[%Hp [H1 H2]]". rewrite /pointer. by iFrame. Qed.

  Lemma integer_split p q it n :
    integer p q it n -∗ integer p (q/2) it n ∗ integer p (q/2) it n.
  Proof.
    iIntros "H". iDestruct "H" as (v Hv) "[H1 H2]".
    iSplitL "H1"; iExists v; by iFrame.
  Qed.

  Lemma string_split p q s :
    cstring_fraction p q s -∗
    cstring_fraction p (q/2) s ∗ cstring_fraction p (q/2) s.
  Proof.
    iIntros "H". iDestruct "H" as (bytes Hbytes) "[H1 H2]".
    iSplitL "H1"; iExists bytes; by iFrame.
  Qed.

  Lemma doc_split p q s :
    optional_cstring_fraction (p,q) s -∗
    optional_cstring_fraction (p,(q/2)%Qp) s ∗ optional_cstring_fraction (p,(q/2)%Qp) s.
  Proof.
    destruct s as [data|]; simpl; first apply string_split.
    iIntros "#H". by iSplit.
  Qed.

  Context {Fn : Type}.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable code : method_def Fn -> iProp Σ.

  Definition method_fields (p : loc) (d : method_def Fn) (q : Qp) :=
    (∃ name doc, ⌜p.2 ≠ 0 ∧ (address (method_code d)).2 ≠ 0⌝ ∗ loc_in_bounds p 32 ∗
      pointer p q name ∗ cstring_fraction name q (method_name d) ∗
      pointer (p +ₗ 8) q (address (method_code d)) ∗
      integer (p +ₗ 16) q i32 (method_flags d) ∗
      pointer (p +ₗ 24) q doc ∗ optional_cstring_fraction (doc,q) (method_doc d))%I.

  Lemma method_split p d q :
    method_fields p d q -∗ method_fields p d (q/2) ∗ method_fields p d (q/2).
  Proof.
    iIntros "H". iDestruct "H" as (name doc Hok) "(#Hb & Hn & Hs & Hf & Hi & Hd & Htext)".
    iDestruct (pointer_split with "Hn") as "[Hn Hn']".
    iDestruct (string_split with "Hs") as "[Hs Hs']".
    iDestruct (pointer_split with "Hf") as "[Hf Hf']".
    iDestruct (integer_split with "Hi") as "[Hi Hi']".
    iDestruct (pointer_split with "Hd") as "[Hd Hd']".
    iDestruct (doc_split with "Htext") as "[Htext Htext']".
    iSplitL "Hn Hs Hf Hi Hd Htext"; iExists name, doc; by iFrame "Hb ∗".
  Qed.

  Lemma method_agree p d d' q q' :
    method_fields p d q -∗ method_fields p d' q' -∗
    ⌜address (method_code d) = address (method_code d') ∧ method_flags d = method_flags d'⌝.
  Proof.
    iIntros "H1 H2".
    iDestruct "H1" as (name doc _) "(_ & _ & _ & [_ Hf] & Hi & _)".
    iDestruct "H2" as (name' doc' _) "(_ & _ & _ & [_ Hf'] & Hi' & _)".
    iDestruct "Hi" as (v [_ Hv]) "Hv". iDestruct "Hi'" as (v' [_ Hv']) "Hv'".
    iDestruct (heap_mapsto_agree with "Hv Hv'") as %Heq.
    { by rewrite (val_to_Z_length _ _ _ Hv) (val_to_Z_length _ _ _ Hv'). }
    iDestruct (heap_mapsto_agree with "Hf Hf'") as %Heq'.
    { by rewrite !val_of_loc_n_length. }
    iPureIntro. split; last congruence.
    apply (f_equal val_to_loc) in Heq'. rewrite !val_to_of_loc in Heq'. congruence.
  Qed.

  (* The caller may register the same static record more than once.
     The code obligation can depend on the decoded calling convention. *)
  Definition method_entry p d :=
    (pinned N (method_fields p d) ∗ □ code d)%I.

  Lemma publish_method p d q :
    method_fields p d q -∗ □ code d ={⊤}=∗ method_entry p d.
  Proof.
    iIntros "Hfields #Hcode". iMod (pin_storage N _ q with "Hfields") as "#H".
    iModIntro. rewrite /method_entry. by iFrame "#".
  Qed.

  Lemma read_method p d :
    method_entry p d ={⊤}=∗ ∃ q, ▷ method_fields p d q ∗ code d.
  Proof.
    iIntros "[#H #Hcode]".
    iMod (read_pinned _ _ (method_split p d) with "H") as (q) "Hfields".
    iModIntro. iExists q. by iFrame.
  Qed.

  Fixpoint table (p : loc) (ds : list (method_def Fn)) : iProp Σ :=
    (⌜p.2 ≠ 0⌝ ∗ loc_in_bounds p 32 ∗
      match ds with
      | [] => pinned N (λ q, pointer p q NULL_loc)
      | d :: tail => method_entry p d ∗ table (p +ₗ 32) tail
      end)%I.

  Definition optional_table (p : loc) ds :=
    ((⌜p = NULL_loc ∧ ds = []⌝) ∨ table p ds)%I.

  Global Instance table_persistent p ds : Persistent (table p ds).
  Proof. induction ds as [|d tail IH] in p |- *; simpl; apply _. Qed.
  Global Instance optional_table_persistent p ds : Persistent (optional_table p ds).
  Proof. rewrite /optional_table. apply _. Qed.
End Storage.
