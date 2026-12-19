From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Errors ExceptionFields CacheProgram ContextEdge.
From SnakeEyes.Iris Require Import Contract Ownership Argument RegisteredContext
  Realization RealizeEffects ExceptionFields.
Require SnakeEyes.Iris.ExceptionSlot SnakeEyes.Iris.BorrowedSlot.

Section Args.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable write : W -> option Id -> W.
  Variable drop : binding Σ Id unit.
  Local Notation src := (owner site).
  Local Notation slot := (ExceptionSlot.value site m Args).
  Local Notation state := (storage γ η site slot).
  Local Notation assign := (BorrowedSlot.assign γ η site m Args write drop).
  Local Notation release := (ExceptionSlot.release_spec γ η site m Args drop).
  Local Notation eligible w := (instance_of (view m) w src = Some src).
  Local Notation install w x := (commit m Args src (Some x) w (write w (Some x))).
  Local Notation changed w err x := (replace m Args src (Some x) w err).

  Definition setter := reindex_binding assign (λ p : Id * Id,Some p.2).

  Lemma realize : realizable drop -> realizable setter.
  Proof. intros Hdrop. apply realize_reindex. by apply BorrowedSlot.realize. Qed.

  Theorem run_set w rs err x :
    install w x ->
    release -∗ root γ x -∗ state w rs err -∗ run setter (src,x) (λ _,
      root γ x ∗ ∃ t,⌜changed w err x t⌝ ∗ state t rs err)%I.
  Proof.
    intros Hcommit.
    exact (BorrowedSlot.run_assign γ η site m Args write drop (Some x) w rs err (Some x)
      (λ _ Hsame,Hsame) Hcommit).
  Qed.

  (* Argument evidence provided by the caller can for example require a
     tuple. This proof needs no change when the runtime checks more. *)
  Variable allowed : Id -> Prop.
  Definition argument q input :=
    (⌜input = Some q ∧ allowed q⌝ ∗ root γ q)%I.
  Definition commits := ∀ w x,eligible w -> allowed x -> install w x.

  Theorem setter_ok :
    ExceptionSlot.identifies site m -> commits -> release -∗
    set_args_spec m (ExceptionSlot.visible γ η site m Args)
      (ExceptionSlot.receiver γ site) argument setter.
  Proof.
    intros Hid Hcommit.
    iIntros "#Hdrop !>" (p q x e v w err Hx) "[%Hp Hr] [%Hq Hv] H".
    destruct Hp as [-> ->]. destruct Hq as [[= ->] Hv].
    specialize (Hid w e Hx). subst e. iDestruct "H" as (rs) "Hw".
    iPoseProof (run_set w rs err q (Hcommit _ _ Hx Hv) with "Hdrop Hv Hw") as "H".
    iApply (run_wand setter with "H"). iIntros (_) "[Hv H]".
    iDestruct "H" as (t Hstep) "Hw".
    iSplitL "Hr"; first by iFrame. iSplitL "Hv"; first by iFrame.
    iExists t. iSplit; first done. by iExists rs.
  Qed.

  (* The getter has a fresh reference to the actual post-callback
     arguments. The setter input is still independently held. *)
  Theorem run_read_back w rs err x :
    install w x ->
    release -∗ root γ x -∗ state w rs err -∗
    run setter (src,x) (λ _,∃ t,⌜changed w err x t⌝ ∗
      run (getter γ η site slot) src (λ v,⌜v = Some (args m t src)⌝ ∗
        root γ x ∗ root γ (args m t src) ∗ state t (register rs v) err))%I.
  Proof.
    iIntros (Hcommit) "Hdrop Hx Hw".
    iPoseProof (run_set w rs err x Hcommit with "Hdrop Hx Hw") as "H".
    iApply (run_wand setter with "H"). iIntros (_) "[Hx H]".
    iDestruct "H" as (t Hstep) "Hw". iExists t. iSplit; first done.
    iPoseProof (run_getter γ η site slot t rs err with "Hw") as "H".
    iApply (run_wand with "H"). iIntros (v) "(-> & Hv & Hw)". by iFrame.
  Qed.
End Args.
