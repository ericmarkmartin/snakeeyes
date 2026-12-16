From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectRefinement Text Codecs Modules Warnings
  ImportCache RelativeNames ImportLevel ImportHooks HookBody HookRefinement StatusPrefix.
From SnakeEyes.Iris Require Import Contract Argument Loan ScalarLoan LoanFrame UnaryRefinement
  Warnings ImportHooks StatusPrefix.
Local Open Scope Z_scope.

Section Warning.
  Context {Σ : gFunctors} {W A O P E H N V B : Type}.
  Variable m : hooks W A O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable live : H -> option O -> iProp Σ.
  Variable string : N -> text -> iProp Σ.
  Variable ssize : V -> Z -> Prop.
  Variable warn : binding Σ (H * N * V) (api_result unit E).
  Variable cls : H.
  Variable msg : N.
  Variable one : V.
  Local Notation category := (Some (deprecation_warning m)).
  Local Notation model := (warning_ops m).

  (* Hold the actual borrowed category and diagnostic for the call.
     A linear implementation need not make these resources persistent. *)
  Definition constants := (live cls category ∗ string msg deprecated)%I.
  Local Notation state := (reserved constants runtime).
  Definition valid := (□ ∀ w,runtime w None -∗
    ⌜admissible model w category⌝ ∗ runtime w None)%I.
  Definition notice := reindex_binding warn (λ _ : unit,(cls,msg,one)).

  Theorem adapt :
    ssize one 1 ->
    valid -∗ warn_spec model runtime live string ssize warn -∗
    loan_operation state scalar scalar (λ _,deprecate m) notice.
  Proof.
    intros Hone. iIntros "#Hvalid #Hwarn !>" (a w) "_ [[Hc Hp] Hw]".
    iDestruct ("Hvalid" with "Hw") as "[%Ha Hw]".
    iPoseProof ("Hwarn" $! cls msg one category deprecated 1 w
      with "[] Hc Hp Hw") as "H"; first by iPureIntro; split; [done|split].
    iApply (run_wand warn with "H"). iIntros (out) "H".
    iDestruct "H" as (t Hwarn) "[[Hc Hp] Hw]".
    iExists t. destruct out; by iFrame.
  Qed.

  Variable bytes : B -> text -> iProp Σ.

  Theorem compose next :
    ssize one 1 ->
    valid -∗ warn_spec model runtime live string ssize warn -∗
    bytes_spec m runtime bytes next -∗
    no_block_spec m state bytes (entry notice next).
  Proof.
    iIntros (Hone) "#Hvalid #Hwarn #Hnext".
    iApply (unary_prefix state (deprecate m) (import_module m) notice next bytes).
    - by iApply (adapt Hone with "Hvalid Hwarn").
    - by iApply (reserve_unary runtime (import_module m) next bytes constants with "Hnext").
  Qed.
End Warning.

Section Projection.
  Context {Σ : gFunctors} {W A O P E B : Type}.
  Variable m : hooks W A O P E.
  Variable p : profile W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable bytes : B -> text -> iProp Σ.
  Local Notation q := (project m).
  Local Notation utf8 := (decode_call
    (codec_ops (module_ops (registry (resolution (engine m))))) UTF8 None).

  Theorem specialize_notice warning decode api :
    compatible p q -> refines warning (deprecate m) ->
    (∀ raw,refines (decode raw) (utf8 raw)) ->
    unary_spec runtime bytes (before warning (import_bytes p decode)) api -∗
    no_block_spec m runtime bytes api.
  Proof.
    intros Hfits Hw Hd.
    apply (unary_refines runtime bytes (before warning (import_bytes p decode)) (no_block m)).
    intros raw. apply refines_chain; first exact Hw.
    intros []. exact (bytes_refines p q Hfits decode utf8 raw (Hd raw)).
  Qed.
End Projection.
