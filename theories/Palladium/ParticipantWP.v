From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants.
From SnakeEyes.Palladium Require Import Language Execution StackWP.

Section Embedding.
  Context {W Id E Frame Native C K A B : Type}.
  Variable p : procedures W Id E Frame Native C K.
  Variable embed : A -> C.
  Variable save : B -> K.
  Variable transition : A -> W * option E -> command Id E A B -> W -> Prop.
  Hypothesis embedded : ∀ c σ cmd w, progress_body p (embed c) σ cmd w <->
    ∃ act, transition c σ act w ∧ cmd = map_command embed save act.

  Context `{!invGS Σ, !ghost_varG Σ (machine_state W E)}.
  Variable δ : gname.
  Local Notation wp := (stack_wp p δ).
  Local Notation token := (machine_token (W:=W) (Id:=E) δ).

  Lemma wp_participant c ks σ Φ :
    (∃ act after, transition c σ act after) ->
    token σ -∗
    (∀ act after, ⌜transition c σ act after⌝ -∗
      token (after,indicator act) ==∗ wp (transfer (map_command embed save act) ks) Φ) -∗
    wp (Executing (embed c) ks) Φ.
  Proof.
    iIntros ((act & after & Ha)) "Ht H".
    iApply (wp_execute p δ _ _ σ with "Ht").
    { exists (map_command embed save act), after. apply embedded. by exists act. }
    iIntros (cmd w Hprogress) "Ht".
    apply embedded in Hprogress as (op & Hmove & ->).
    iEval (rewrite indicator_map) in "Ht". by iApply ("H" $! op w with "[//] Ht").
  Qed.
End Embedding.

Section Languages.
  Context {W Id E Frame Native A B C D : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable python : participant W Id E Frame A B.
  Variable native : participant W Id E (option Native) C D.
  Context `{!invGS Σ, !ghost_varG Σ (machine_state W E)}.
  Variable δ : gname.
  Local Notation p := (mixed choose python native).
  Local Notation wp := (stack_wp p δ).
  Local Notation token := (machine_token (W:=W) (Id:=E) δ).

  Lemma wp_python_step c ks σ Φ :
    (∃ act after, move python c σ act after) ->
    token σ -∗
    (∀ act after, ⌜move python c σ act after⌝ -∗
      token (after,indicator act) ==∗ wp (transfer (map_command inl inl act) ks) Φ) -∗
    wp (Executing (inl c) ks) Φ.
  Proof. apply (wp_participant p inl inl (move python)). by intros. Qed.

  Lemma wp_native_step c ks σ Φ :
    (∃ act after, move native c σ act after) ->
    token σ -∗
    (∀ act after, ⌜move native c σ act after⌝ -∗
      token (after,indicator act) ==∗ wp (transfer (map_command inr inr act) ks) Φ) -∗
    wp (Executing (inr c) ks) Φ.
  Proof. apply (wp_participant p inr inr (move native)). by intros. Qed.
End Languages.
