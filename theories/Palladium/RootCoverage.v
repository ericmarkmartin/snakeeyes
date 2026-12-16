From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects.
From SnakeEyes.Iris Require Import Ownership RootList.
From SnakeEyes.Palladium Require Import Expression ExpressionOwnership ExpressionBoundary.

(* Coverage concerns identities, while the Iris ledger keeps exact
   occurrence counts. Copying a reference needs a live object. *)
Definition covers {Id} (held need : list Id) := ∀ x, x ∈ need -> x ∈ held.

Lemma covers_refl {Id} (xs : list Id) : covers xs xs.
Proof. by intros x. Qed.

Lemma covers_trans {Id} (xs ys zs : list Id) :
  covers xs ys -> covers ys zs -> covers xs zs.
Proof. by intros Hxy Hyz x Hx; apply Hxy, Hyz. Qed.

Section Support.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation frame := (protected_frame γ heap (private_roots extra)).
  Local Notation supports := (supports_expression γ heap (private_roots extra)).

  Lemma keep_roots held more w err :
    frame (held ++ more) w err ⊣⊢ frame held w err ∗ list_roots γ more.
  Proof.
    iSplit.
    - rewrite /protected_frame list_roots_app.
      iIntros "[H [Hheld $]]". iDestruct "H" as (rs) "[Hstore Hextra]".
      by iApply (recover_ledger with "Hstore Hextra Hheld").
    - iIntros "[[H Hheld] Hmore]". iDestruct "H" as (rs) "[Hstore Hextra]".
      iApply (recover_ledger with "Hstore Hextra"). rewrite list_roots_app. iFrame.
  Qed.

  Lemma support_more held more w action :
    supports held w action -∗ supports (held ++ more) w action.
  Proof.
    iIntros "H Hbefore". iDestruct (keep_roots with "Hbefore") as "[Hheld Hmore]".
    iMod ("H" with "Hheld") as "[$ H]". iModIntro.
    iIntros (r t Hr). iMod ("H" with "[//]") as "H".
    iModIntro. rewrite (app_assoc (result_roots r) held more). iApply keep_roots. iFrame.
  Qed.

  (* Temporarily acquire one root for each occurrence expected by
     the old operation proof. Preserve the caller's whole ledger.
     Return every temporary root after the update, on both exits. *)
  Theorem support_covered need held w action :
    covers held need ->
    supports need w action -∗ supports held w action.
  Proof.
    iIntros (Hcover) "H Hheld".
    iDestruct (protected_live with "Hheld") as %[_ Hlive].
    have Hneed : Forall (live (heap w)) need.
    { rewrite Forall_forall in Hlive. apply Forall_forall.
      intros x Hx. by apply Hlive, Hcover. }
    iMod (acquire_temporaries _ _ _ _ _ _ _ Hneed with "Hheld") as "Hbefore".
    iMod (support_more need held with "H Hbefore") as "[$ H]". iModIntro.
    iIntros (out after Hr). iMod ("H" with "[//]") as "H".
    by iApply (release_temporaries with "H").
  Qed.
End Support.
