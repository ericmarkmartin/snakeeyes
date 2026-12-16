From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Execution Lockstep SequentialWP.

Section Stack.
  Context {W Id E Frame Native C K : Type}.
  Variable p : procedures W Id E Frame Native C K.
  Local Notation term := (control Id E C K).
  Local Notation reply := (api_result Id E).
  Local Notation state := (W * option E)%type.

  Lemma stack_laws : LanguageMixin CallStack.Finished completed (quiet (stack_step p)).
  Proof.
    constructor; first done.
    - intros [f xs ks|c ks|r ks|r] v Hv; try done. by injection Hv as ->.
    - intros a σ κ b τ forks (_ & _ & Hmove). by destruct Hmove.
  Qed.
  Definition stack_sequence := Sequential CallStack.Finished completed (stack_step p) stack_laws.
  Definition stack_language := sequential_language stack_sequence.

  Context `{!invGS Σ, !ghost_varG Σ state}.
  Variable δ : gname.
  Local Notation token := (machine_token (W:=W) (Id:=E) δ).
  Local Notation args := (Id * list Id)%type.
  Definition stack_wp := sequential_wp stack_sequence δ.
  Local Notation wp := stack_wp.
  Implicit Types (ks : list K) (σ : state) (Φ : reply -> iProp Σ).

  (* A linked call must run safely in every caller stack. Its
     continuation receives the actual returned identity or exception,
     and must resume the very stack that was suspended. *)
  Definition stack_entry (start : args -> list K -> term) : binding Σ args reply.
  Proof.
    refine {| run := λ a Φ, (∀ ks Ψ, (∀ out, Φ out -∗ wp (Returning out ks) Ψ) -∗
      wp (start a ks) Ψ)%I |}.
    iIntros (a Φ Ψ) "H Hpost". iIntros (ks R) "Hk".
    iApply "H". iIntros (out) "H". iApply "Hk". by iApply "Hpost".
  Defined.

  Definition stack_call := stack_entry (λ a ks, Dispatching a.1 a.2 ks).
  Definition stack_body k := stack_entry (λ a ks, Executing (begin_body p k a.1 a.2) ks).

  Lemma wp_execute code ks σ Φ :
    (∃ act after, progress_body p code σ act after) ->
    token σ -∗
    (∀ act after, ⌜progress_body p code σ act after⌝ -∗
      token (after,indicator act) ==∗ wp (transfer act ks) Φ) -∗
    wp (Executing code ks) Φ.
  Proof.
    iIntros ((act & after & Hstep)) "Ht H".
    iApply (sequential_lift stack_sequence δ _ σ with "Ht").
    { do 2 eexists. by apply BodyStep. }
    iIntros (q τ Hmove) "Ht". apply executing_step in Hmove as (op & w & Ha & -> & ->).
    by iApply ("H" $! op w with "[//] Ht").
  Qed.

  Lemma wp_resume k ks w out Φ :
    token (w,pending out) -∗
    (token (w,pending out) -∗ wp (Executing (resume_body p k out) ks) Φ) -∗
    wp (Returning out (k :: ks)) Φ.
  Proof.
    iIntros "Ht H".
    iApply (sequential_lift stack_sequence δ _ (w,pending out) with "Ht").
    { do 2 eexists. apply ResumeBody. }
    iIntros (q τ Hmove) "Ht". apply returning_step in Hmove as [-> ->].
    iModIntro. by iApply "H".
  Qed.

  Lemma wp_finish w out Φ :
    token (w,pending out) -∗ (token (w,pending out) -∗ Φ out) -∗
    wp (Returning out []) Φ.
  Proof.
    iIntros "Ht H".
    iApply (sequential_lift stack_sequence δ _ (w,pending out) with "Ht").
    { do 2 eexists. apply FinishBody. }
    iIntros (q τ Hmove) "Ht". apply returning_step in Hmove as [-> ->].
    iModIntro. iApply (sequential_done stack_sequence δ). by iApply "H".
  Qed.
End Stack.
