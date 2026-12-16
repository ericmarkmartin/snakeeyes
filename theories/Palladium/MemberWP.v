From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants.
From SnakeEyes.Palladium Require Import Language Execution StackWP ParticipantWP ParticipantSum.

Section Embedding.
  Context {W Id E Frame Native C K L A B : Type}
    `{!invGS Σ, !ghost_varG Σ (machine_state W E)}.
  Variable p : procedures W Id E Frame Native C K.
  Context {part : participant W Id E L A B}.
  Variable member : participant_embedding part (program_part p).
  Variable δ : gname.
  Local Notation stack := (stack_wp p δ).
  Local Notation token := (machine_token (W:=W) (Id:=E) δ).
  Local Notation code := (member_code member).
  Local Notation slot := (member_slot member).

  Lemma wp_member_step c ks σ Φ :
    (∃ act after, move part c σ act after) ->
    token σ -∗
    (∀ act after, ⌜move part c σ act after⌝ -∗
      token (after,indicator act) ==∗ stack (transfer (map_command code slot act) ks) Φ) -∗
    stack (Executing (code c) ks) Φ.
  Proof. apply (wp_participant p code slot (move part) (member_step member)). Qed.

  Lemma wp_member_resume k ks w out Φ :
    token (w,pending out) -∗
    (token (w,pending out) -∗ stack (Executing (code (restore part k out)) ks) Φ) -∗
    stack (Returning out (slot k :: ks)) Φ.
  Proof.
    iIntros "Ht H". iApply (wp_resume p δ _ _ w with "Ht").
    rewrite -(member_resume member). done.
  Qed.
End Embedding.
