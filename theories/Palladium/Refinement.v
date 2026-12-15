From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result.
From SnakeEyes.Iris Require Import Contract Ownership.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing.

(* Entailment can redistribute evidence, including linear resources,
   between aliases. The identities at every local position must remain
   the same, so the frame still has exactly the roots it needs. *)
Section Refinement.
  Context {Σ : gFunctors} {W Id : Type}.
  Implicit Types (Γ Δ Θ : environment Σ W Id) (x : Id) (R S T : refinement Σ W Id).

  Definition refines R S := ∀ w x, R w x ⊢ S w x.
  Definition entails_env Γ Δ :=
    names Γ = names Δ ∧ ∀ w, evidence Γ w ⊢ evidence Δ w.

  Lemma entails_refl Γ : entails_env Γ Γ.
  Proof. split; first done. by iIntros. Qed.

  Lemma entails_trans Γ Δ Θ : entails_env Γ Δ -> entails_env Δ Θ -> entails_env Γ Θ.
  Proof.
    intros [H1 Hpre] [H2 Hpost]. split; first congruence.
    iIntros (w) "H". iApply Hpost. by iApply Hpre.
  Qed.

  Lemma entails_cons Γ Δ x R S :
    refines R S -> entails_env Γ Δ -> entails_env ((x,R)::Γ) ((x,S)::Δ).
  Proof.
    intros Hhead [Hnames Htail]. split.
    - unfold names in *. by rewrite !fmap_cons Hnames.
    - intros w. rewrite /evidence !big_sepL_cons. iIntros "[Hx H]".
      iSplitL "Hx"; [by iApply Hhead|by iApply Htail].
  Qed.

  Lemma weaken_head Γ x R : entails_env ((x,R)::Γ) ((x,unknown)::Γ).
  Proof. apply entails_cons; last apply entails_refl. by iIntros. Qed.

  Lemma alias_transfer Γ x R S :
    entails_env ((x,R)::(x,S)::Γ) ((x,S)::(x,R)::Γ).
  Proof.
    split; first done. intros w. rewrite /evidence !big_sepL_cons.
    by iIntros "($ & $ & $)".
  Qed.

  Lemma local_refinement Γ i x R w :
    Γ !! i = Some (x,R) -> evidence Γ w -∗ R w x.
  Proof.
    iIntros (Hi) "H". iDestruct (big_sepL_lookup _ _ _ _ Hi with "H") as "HR". done.
  Qed.

  Lemma under_prefix Γ Δ Θ :
    entails_env Γ Δ -> entails_env (Θ ++ Γ) (Θ ++ Δ).
  Proof.
    intros Hsub. induction Θ as [|[x R] Θ IH]; first done.
    apply entails_cons; last exact IH. by iIntros.
  Qed.

  Lemma split_at_alias Γ Δ x R S T :
    (∀ w, R w x ⊢ S w x ∗ T w x) ->
    entails_env ((x,unknown)::(Γ ++ (x,R)::Δ)) ((x,S)::(Γ ++ (x,T)::Δ)).
  Proof.
    intros Hsplit. split; first by rewrite /names !fmap_cons !fmap_app.
    intros w. rewrite /evidence !big_sepL_cons !big_sepL_app.
    rewrite !big_sepL_cons. iIntros "(_ & $ & H & $)". by iApply Hsplit.
  Qed.

  Lemma join_at_alias Γ Δ x R S T :
    (∀ w, S w x ∗ T w x ⊢ R w x) ->
    entails_env ((x,S)::(Γ ++ (x,T)::Δ)) ((x,unknown)::(Γ ++ (x,R)::Δ)).
  Proof.
    intros Hjoin. split; first by rewrite /names !fmap_cons !fmap_app.
    intros w. rewrite /evidence !big_sepL_cons !big_sepL_app.
    rewrite !big_sepL_cons. iIntros "(HS & $ & HT & $)". by iApply (Hjoin with "[$HS $HT]").
  Qed.
End Refinement.

Section Consequence.
  Context {W Slot F : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (machine_state W Id)}.
  Variable m : runtime_model W Id Slot F.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation env := (environment Σ W Id).
  Local Notation post := (postcondition Σ W Id).
  Local Notation check := (typed_regs m γ δ heap extra).
  Local Notation operation := (operation_typed γ δ heap extra).
  Implicit Types (Γ Δ Θ : env) (Q R : post).

  (* The primitive sees its explicit receiver root and the supplied
     evidence. The enclosing instruction is responsible for checking
     its local index and the identities in the next frame. *)
  Lemma operation_evidence {A} (action : Id -> W -> api_result A Id -> W -> Prop)
      x Γ Δ K L :
    operation action Γ x K ->
    (∀ w, evidence Δ w ⊢ evidence Γ w) -> (∀ after out, K after out ⊢ L after out) ->
    operation action Δ x L.
  Proof.
    iIntros (Hcall Hpre Hpost w) "Hx Hw Henv".
    iPoseProof (Hpre w with "Henv") as "Henv".
    iApply (run_wand (transition_binding δ action) with "[Hx Hw Henv]").
    { by iApply (Hcall w with "Hx Hw Henv"). }
    iIntros (r) "H". iDestruct "H" as (after) "(Hx & Hw & HK)".
    iExists after. iFrame "Hx Hw". by iApply Hpost.
  Qed.

  Lemma operation_consequence {A} (action : Id -> W -> api_result A Id -> W -> Prop)
      x Γ Δ K L :
    operation action Γ x K ->
    entails_env Δ Γ -> (∀ after out, K after out ⊢ L after out) ->
    operation action Δ x L.
  Proof.
    intros Hcall [_ Hpre] Hpost. exact (operation_evidence _ _ _ _ _ _ Hcall Hpre Hpost).
  Qed.

  (* Derived by induction on the original typing derivation. In
     particular, the call rules still demand a proof for every
     world and every exceptional result. *)
  Theorem typed_consequence Γ zs body Q :
    check Γ zs body Q ->
    ∀ Θ R, entails_env Θ Γ -> (∀ w out, Q w out ⊢ R w out) ->
      check Θ zs body R.
  Proof.
    intros Htyped. induction Htyped as
      [Γ zs i x next Q Hi _ IH|Γ Δ zs f i x next Q Hi Hnames Hcall _ IH|
       Γ zs i x Q Hi Hlength|Γ zs z Q Hpost|
       Γ D P zs i x next Q Hi Hbind Hnames _ IH|
       Γ zs i z yes no Q Hi _ IHyes _ IHno|Γ zs i z Q Hi Hpost|
       Γ D P zs i n x next Q Hi Hitem Hnames _ IH|
       Γ Δ D N P zs f i x yes no Q Hi Hnames Hsep Htry Hfailure _ IHyes _ IHno|
       Γ zs i e Q Hi Hsep Hvalid Hpost|
       Γ L D A B zs body Q HL HD Hcases _ IHleft _ IHright]; intros Θ R Hpre Hout;
       destruct Hpre as [Hids Henv].
    - eapply TyCopy with (x := x); first by rewrite Hids.
      apply IH; last done. apply entails_cons; last done. by iIntros.
    - eapply TyCall with (x := x) (Δ := Δ); [by rewrite Hids|by rewrite Hids| |].
      + eapply operation_consequence; [exact Hcall|done|].
        intros w [[]|e]; first done. apply Hout.
      + apply IH; [apply entails_refl|done].
    - eapply TyLength with (x := x); first by rewrite Hids.
      eapply operation_consequence; [exact Hlength|done|]. intros w out. apply Hout.
    - apply TyConstant. iIntros (w) "H". iApply Hout. iApply Hpost. by iApply Henv.
    - eapply TyBindLength with (x := x) (D := D) (P := P); first by rewrite Hids.
      + eapply operation_consequence; [exact Hbind|done|].
        intros w [n|e]; first done. apply Hout.
      + intros z Hz. rewrite Hids. by apply Hnames.
      + intros z Hz. apply (IH z Hz); [apply entails_refl|done].
    - eapply TyIfZero; first exact Hi.
      + intros Hz. by apply (IHyes Hz).
      + intros Hz. by apply (IHno Hz).
    - eapply TyReturnScalar; first exact Hi.
      iIntros (w) "H". iApply Hout. iApply Hpost. by iApply Henv.
    - eapply TyBindItem with (x := x) (D := D) (P := P); first by rewrite Hids.
      + eapply operation_consequence; [exact Hitem|done|].
        intros w [y|e]; first done. apply Hout.
      + intros y Hy. rewrite Hids. by apply Hnames.
      + intros y Hy. apply (IH y Hy); [apply entails_refl|done].
    - eapply TyTryCall with (x := x) (Δ := Δ) (D := D) (N := N) (P := P);
        [by rewrite Hids|by rewrite Hids|done| | | |].
      + eapply operation_consequence; [exact Htry|done|]. by iIntros.
      + intros e He. rewrite Hids. by apply Hfailure.
      + intros HN. apply (IHyes HN); [apply entails_refl|done].
      + intros e He. apply (IHno e He); [apply entails_refl|done].
    - eapply TyRaiseLocal with (e := e); [by rewrite Hids|done| |].
      + iIntros (w) "Hw H". iApply (Hvalid w with "Hw"). by iApply Henv.
      + iIntros (w) "H". iApply Hout. iApply Hpost. by iApply Henv.
    - eapply TyCases with (L := L) (R := D) (A := A) (B := B);
        [by rewrite Hids|by rewrite Hids| | |].
      + iIntros (w) "H". iApply Hcases. by iApply Henv.
      + intros HA. apply (IHleft HA); [apply entails_refl|done].
      + intros HB. apply (IHright HB); [apply entails_refl|done].
  Qed.

  Lemma typed_pre Γ Δ zs body Q :
    entails_env Γ Δ -> check Δ zs body Q -> check Γ zs body Q.
  Proof. intros Hsub Hbody. eapply typed_consequence; [exact Hbody|done|]. by iIntros. Qed.

  Lemma typed_post Γ zs body Q R :
    check Γ zs body Q -> (∀ w out, Q w out ⊢ R w out) -> check Γ zs body R.
  Proof. intros Hbody Hpost. eapply typed_consequence; [exact Hbody|apply entails_refl|done]. Qed.

  Lemma copy_split Γ Δ zs x (A B C : refinement Σ W Id) body Q :
    (∀ w, A w x ⊢ B w x ∗ C w x) ->
    check ((x,B)::(Γ ++ (x,C)::Δ)) zs body Q ->
    check (Γ ++ (x,A)::Δ) zs (Copy (length Γ) body) Q.
  Proof.
    intros Hsplit Hbody. eapply TyCopy with (x := x).
    - clear Hbody. induction Γ; first done. exact IHΓ.
    - eapply typed_pre; last exact Hbody. by apply split_at_alias.
  Qed.
End Consequence.
