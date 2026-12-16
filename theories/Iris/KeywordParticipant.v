From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text TupleView ParseArgs ParseKeywords
  ParseUnits ParseSparse SparsePinned KeywordCode KeywordScan KeywordEvaluate
  KeywordFinalizer KeywordFrames KeywordShape.
From SnakeEyes.Iris Require Import Contract Realization Ownership GraphBootstrap ParseUnits KeywordMixed
  KeywordReader KeywordFrames KeywordFinalizer.

(* Read both input summaries from the finite model. Callers can supply
   distinct external handle, format, table and cursor representations. *)
Definition summary w :=
  (default [] (read_tuple (heap w) tuple),length (rows w)).
Definition pair := KeywordReader.view tuple (Some dictionary) summary.
Definition operations (_ : nat) (_ : option nat) := controls model.

Lemma open_pair how :
  pair (start how) tuple (Some dictionary) [exporter] (count how).
Proof. rewrite /pair /KeywordReader.view /summary tuple_exporter. done. Qed.

Lemma supported_fields a : one (units model) a.
Proof. by destruct a. Qed.

Lemma valid_arguments w : Forall positional (summary w).1.
Proof. rewrite /summary tuple_exporter. repeat constructor. Qed.

Definition bytes := [115%Z;42%Z;124%Z;79%Z;36%Z;112%Z].

Lemma sample_profile {D} (p q r : D) how fmt :
  matches_body bytes fmt ->
  profile pair (units model) operations allowed 3 specification [p;q;r]
    (start how) limits fmt sparse_names tuple (Some dictionary) [exporter] (count how).
Proof.
  intros Hfmt. split.
  - split; first done. split; first by simpl; lia. split; [apply names_valid|done].
  - split; first done. split; first done. split; [apply open_pair|apply units_safe].
Qed.

Section Entry.
  Context `{!objectsG Σ nat, !ghost_varG Σ (world * option nat * option nat),
    !ghost_varG Σ (field * cell_state value)}.
  Variable γ : object_names.
  Variable η : gname.
  Context {H F N C : Type}.
  Variable reference : H -> option nat -> iProp Σ.
  Variable name : F -> text -> iProp Σ.
  Variable table : N -> list text -> iProp Σ.
  Variable cursor : C -> list gname -> iProp Σ.

  Local Notation live := (runtime γ η).
  Local Notation engine := (entry (C:=C) model live (held γ η) (slot γ) positional allowed
    reference name table tuple (Some dictionary) summary).

  Theorem api_contract n :
    ⊢ mixed_spec pair (units model) operations allowed live reference (slot γ)
      name table cursor n engine.
  Proof. apply entry_spec; [apply supported_fields|apply valid_arguments]. Qed.

  Theorem machine_available : realizable engine.
  Proof. apply entry_available, primitive_updates. Qed.

  Definition header h k f ns a ds fmt :=
    KeywordMixed.header reference name table cursor h k f ns a ds tuple (Some dictionary)
      fmt sparse_names.

  Theorem run_parser h k f ns a p q r fmt how :
    matches_body bytes fmt ->
    header h k f ns a [p;q;r] fmt -∗ fresh (slot γ) specification [p;q;r] -∗
    live (start how) None -∗
    run engine (h,k,f,ns,a,[p;q;r]) (λ actual,
      ⌜actual = response how⌝ ∗ header h k f ns a [p;q;r] fmt ∗
      slots (slot γ) specification [p;q;r] (outputs (response how)) ∗
      live (finished how) (pending (status how))).
  Proof.
    iIntros (Hfmt) "Hhead Hd Hw".
    iPoseProof (api_contract 3) as "#Hapi".
    iPoseProof ("Hapi" $! h k f ns a [p;q;r] specification (start how) limits fmt
      sparse_names tuple (Some dictionary) [exporter] (count how)
      with "[] Hhead Hd Hw") as "H"; first by iPureIntro; apply sample_profile.
    iApply (run_wand with "H"). iIntros (actual) "[$ H]".
    iDestruct "H" as (after Hrun) "[Hd Hw]".
    apply (paths how) in Hrun as [-> ->]. by iFrame.
  Qed.

  Theorem realized_parser h k f ns a p q r fmt how :
    matches_body bytes fmt ->
    header h k f ns a [p;q;r] fmt -∗ fresh (slot γ) specification [p;q;r] -∗
    live (start how) None ==∗
      header h k f ns a [p;q;r] fmt ∗
      slot γ Export p (match how with Add => Stored Ticket | _ => Disposed Ticket end) ∗
      slot γ Optional q Unchanged ∗ slot γ Test r (Stored Flag) ∗
      live (finished how) (pending (status how)).
  Proof.
    iIntros (Hfmt) "Hhead Hd Hw".
    iPoseProof (run_parser h k f ns a p q r fmt how Hfmt with "Hhead Hd Hw") as "H".
    iMod (machine_available _ _ with "H") as (actual) "(_ & $ & ($ & $ & $ & _) & $)". done.
  Qed.
End Entry.

Section Bootstrap.
  Context `{!objectsG Σ nat, !ghost_varG Σ (world * option nat * option nat),
    !ghost_varG Σ (field * cell_state value)}.

  Definition argument γ (h : nat) (x : option nat) :=
    (⌜x = Some h⌝ ∗ root γ h)%I.
  Definition same {A} (x y : A) := (⌜x = y⌝ : iProp Σ)%I.
  Definition direct (_ : unit) (_ : list gname) := (emp : iProp Σ)%I.

  (* Run an arbitrary client on the tuple and dictionary of a fresh
     graph. The caller gets all original roots back together with its
     own postcondition, which may still carry a live buffer ticket. *)
  Theorem with_inputs how fmt (Φ : object_names -> gname -> gname -> gname -> gname -> iProp Σ) :
    (∀ γ η p q r, header (argument γ) same same direct tuple dictionary fmt sparse_names
      tt [p;q;r] fmt -∗ fresh (slot γ) specification [p;q;r] -∗ runtime γ η (start how) None ==∗
        header (argument γ) same same direct tuple dictionary fmt sparse_names tt [p;q;r] fmt ∗
        Φ γ η p q r) -∗
    |==> ∃ γ η p q r, ([∗ mset] x ∈ fixed, root γ x) ∗ Φ γ η p q r.
  Proof.
    iIntros "Hrun".
    iMod (bootstrap_graph _ _ (closed (start how)) (rooted_at (start how)))
      as (γ) "(Hs & _ & Hroots)".
    iEval (rewrite /fixed !big_sepMS_disj_union !big_sepMS_singleton) in "Hroots".
    iDestruct "Hroots" as "[[[[[[[[Ht Hd] Hp1] Hp2] Hp3] Hp4] Hp5] Hp6] Hp7]".
    iMod (ghost_var_alloc (start how,@None nat,@None nat)) as (η) "Hv".
    iMod (ghost_var_alloc (Export,@Unchanged value)) as (p) "Hp".
    iMod (ghost_var_alloc (Optional,@Unchanged value)) as (q) "Hq".
    iMod (ghost_var_alloc (Test,@Unchanged value)) as (r) "Hr".
    iMod ("Hrun" $! γ η p q r with "[Ht Hd] [Hp Hq Hr] [Hs Hv]")
      as "(([_ Ht] & [_ Hd] & _) & Hpost)".
    - rewrite /header /KeywordMixed.header /argument /same /direct. by iFrame.
    - by iFrame.
    - iExists fixed. iFrame. iPureIntro. split; [exact absent|done].
    - iModIntro. iExists γ,η,p,q,r. iFrame "Hpost".
      rewrite /fixed !big_sepMS_disj_union !big_sepMS_singleton. by iFrame.
  Qed.

  (* Use the actual tuple/dictionary roots of the imported graph for
     the two input loans. An arbitrary opaque suffix is allowed. *)
  Theorem live_call how fmt :
    matches_body bytes fmt ->
    ⊢ |==> ∃ γ η p q r,
      runtime γ η (finished how) (pending (status how)) ∗
      ([∗ mset] x ∈ fixed, root γ x) ∗
      slot γ Export p (match how with Add => Stored Ticket | _ => Disposed Ticket end) ∗
      slot γ Optional q Unchanged ∗ slot γ Test r (Stored Flag) ∗
      retired γ predicate.
  Proof.
    iIntros (Hfmt).
    iMod (with_inputs how fmt (λ γ η p q r,
      runtime γ η (finished how) (pending (status how)) ∗
      slot γ Export p (match how with Add => Stored Ticket | _ => Disposed Ticket end) ∗
      slot γ Optional q Unchanged ∗ slot γ Test r (Stored Flag))%I with "[]")
      as (γ η p q r) "(Hroots & Hw & Hp & Hq & Hr)".
    - iIntros (γ η p q r) "Hhead Hslots Hw".
      iMod (realized_parser γ η (argument γ) same same direct tuple dictionary fmt sparse_names
        tt p q r fmt how Hfmt with "Hhead Hslots Hw") as "($ & $ & $ & $ & $)". done.
    - iAssert (retired γ predicate) as "#Hdead".
      { iDestruct "Hw" as (rs _) "(_ & _ & _ & _ & Hretired)". done. }
      iModIntro. iExists γ,η,p,q,r. by iFrame.
  Qed.
End Bootstrap.
