From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop RetryOnce.
From SnakeEyes.Iris Require Import Ownership Size.
From SnakeEyes.Palladium Require Import FrameProjection RetryBinding.

Definition extend_release {W S E} (release : E -> W -> W -> Prop) e (v t : W * S) :=
  release e v.1 t.1 ∧ t.2 = v.2.

Section Projection.
  Context {W V Id : Type}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable release : Id -> W -> W -> Prop.
  Variable cleanup : Id -> V -> V -> Prop.

  (* As for an ordinary frame operation, an implementation may refine
     the public choice of cleanup outcomes. The proof must cover every
     actual cleanup and supply progress whenever the public one can run. *)
  Definition projects_release := ∀ e v, valid v ->
    ((∃ w, release e (view v) w) -> ∃ t, cleanup e v t) ∧
    (∀ t, cleanup e v t -> release e (view v) (view t) ∧ valid t).

  Theorem projects_retry (public : positional W Id Id) (actual : positional V Id Id) :
    projects_release -> projects_calls view valid public actual ->
    projects_calls view valid
      (λ f xs, retry_once (public f xs) release)
      (λ f xs, retry_once (actual f xs) cleanup).
  Proof.
    intros Hcleanup Hcall f xs v r t Hretry Hv.
    destruct Hretry as [(x & -> & Hrun)|(fresh & (e & mid & Hfirst & Hclear) & Hsecond)].
    - destruct (Hcall _ _ _ _ _ Hrun Hv) as [Hpublic Ht].
      split; last done. left. by exists x.
    - destruct (Hcall _ _ _ _ _ Hfirst Hv) as [Hpublic Hmid].
      destruct (proj2 (Hcleanup _ _ Hmid) _ Hclear) as [Hrelease Hfresh].
      destruct (Hcall _ _ _ _ _ Hsecond Hfresh) as [Hlast Ht].
      split; last done. right. exists (view fresh). split; last done. by exists e,(view mid).
  Qed.

  Context `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable private : V -> option Id -> iProp Σ.

  Theorem project_release_resources :
    projects_release ->
    (∀ v e, private v (Some e) -∗ ⌜valid v⌝) ->
    (∀ e v t, valid v -> valid t -> cleanup e v t -> private v (Some e) ==∗ private t None) ->
    supports_release release (graph_runtime heap γ id extra) -∗
    supports_release cleanup (graph_runtime (λ v, heap (view v)) γ id
      (λ v err, extra (view v) err ∗ private v err)%I).
  Proof.
    intros Hproject Hvalid Hprivate. iIntros "#H !>" (e v) "[Hs [He Hp]]".
    iDestruct (Hvalid with "Hp") as %Hv.
    destruct (Hproject e v Hv) as [Hprogress Hall].
    iDestruct ("H" $! e (view v) with "[$Hs $He]") as "[%Hen Hstep]".
    iSplit; first by iPureIntro; apply Hprogress.
    iIntros (t Hrun). destruct (Hall t Hrun) as [Hrelease Ht].
    iMod ("Hstep" $! (view t) with "[//]") as "[Hs He]".
    iMod (Hprivate _ _ _ Hv Ht Hrun with "Hp") as "Hp". by iFrame.
  Qed.
End Projection.

Section Products.
  Context {W S Aux E : Type}.
  Variable release : E -> W -> W -> Prop.

  Lemma release_product (valid : W * S -> Prop) :
    (∀ v t, v.2 = t.2 -> valid v -> valid t) ->
    projects_release fst valid release (extend_release release).
  Proof.
    intros Hvalid e [w s] Hv. split.
    - intros [u Hu]. by exists (u,s).
    - intros [u t] [Hu H]. cbn in H. subst t. split; first done. by apply (Hvalid (w,s)).
  Qed.

  Lemma release_double (valid : (W * Aux) * S -> Prop) :
    (∀ v t, v.1.2 = t.1.2 -> v.2 = t.2 -> valid v -> valid t) ->
    projects_release (λ v, v.1.1) valid release (extend_release (extend_release release)).
  Proof.
    intros Hvalid e [[w i] s] Hv. split.
    - intros [u Hu]. by exists ((u,i),s).
    - intros [[u j] t] [[Hu Hi] Hs]. cbn in Hi, Hs. subst j t. split; first done. by apply (Hvalid ((w,i),s)).
  Qed.
End Products.
