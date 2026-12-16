From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Modules ImportCache RelativeNames
  ImportLevel CacheProgram ImportSurface ByteImportRunner.
From SnakeEyes.CAPI Require Import Unary Reference Exception AsciiConversion Discard.
From SnakeEyes.Examples.ImportLevel Require Import ByteClients.

(* Synchronize a separate graph interpretation with both returns
   inside the generated indicator client. The observation at the
   second return can depend on the release transition itself. *)
Section Success.
  Context `{!refinedcG Σ, Countable Id} {S : Type}.
  Variable b : source S Id.
  Variable runtime : S -> option Id -> iProp Σ.
  Variable owned : loc -> Id -> iProp Σ.
  Variable exception_type : S -> Id -> loc.
  Variable top api client occurred drop : loc.
  Local Notation m := (bytes_profile b).
  Local Notation release := (release_value (module_ops (registry (resolution m)))).
  Local Notation resume x t := (dispose (cache_ops (callbacks b)) x None t).

  Theorem wp_at_release arg input s x t (post : S -> iProp Σ) :
    lawful b -> allowed b input s -> run_bytes b input s = (Returned x,t) ->
    discards b runtime owned exception_type top api client occurred drop -∗
    name arg input -∗ runtime s None -∗
    (|==> ∀ after, ⌜release x None t after⌝ ==∗ post after) -∗
    WP call_ptr client arg.1 {{ v,name arg input ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime (resume x t) None ∗ post (resume x t) }}.
  Proof.
    iIntros (Hok Hallowed Hrun) "(Hcalls & Hfn & Hd & Ho) Harg Hw Hprepare".
    set action := (λ item err mid,item = Some x ∧ err = (None : option Id) ∧ mid = t).
    set settled := (λ (_ _ : option Id) (before after : S), (name arg input ∗ post after)%I).
    iPoseProof (wp_discard_at runtime owned release exception_type action client occurred
      top drop arg.1 settled with "Hfn Hd Ho [Hcalls Harg Hw Hprepare]") as "H".
    - iPoseProof (wp_reply b runtime owned top api arg input s (Returned x) t Hok Hallowed Hrun
        with "Hcalls Harg Hw") as "H".
      iApply wp_fupd. iApply (wp_wand with "H"). iIntros (v) "[Harg [Hr Hw]]".
      iMod "Hprepare" as "Hprepare". iModIntro.
      iExists (Some x),None,t. iFrame "Hr Hw". iSplit; first done.
      iIntros (after Hdrop). iFrame "Harg". by iApply "Hprepare".
    - iApply (wp_wand with "H"). iIntros (v) "H".
      iDestruct "H" as (item err mid after [-> [-> ->]] Hdrop) "(($ & Hpost) & %Hi & Hw)".
      change (after = resume x t) in Hdrop. subst after. by iFrame.
  Qed.
End Success.
