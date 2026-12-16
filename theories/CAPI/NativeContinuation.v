From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.CAPI Require Import NativeActivation.

(* The nested call supplies an observation of its final state. The
   continuation consumes that observation only after the C frame
   has finished processing the result and released its slots. *)
Definition via_activation {W Id Σ} (σ : state) (next : return_rule)
    (post : api_result Id Id -> W * state -> iProp Σ) r (u : W * state) :=
  (∃ φ v, ⌜u.2.(st_fntbl) = σ.(st_fntbl) ∧ next φ v u.2⌝ ∗
    (∀ τ, ⌜τ.(st_fntbl) = σ.(st_fntbl)⌝ -∗ ⌜φ v τ⌝ -∗ post r (u.1,τ)))%I.

Section Composition.
  Context {W Id : Type} {Σ : gFunctors}.
  Variable post : api_result Id Id -> W * state -> iProp Σ.

  Lemma activation_done σ r u :
    via_activation σ (λ φ, φ) post r u -∗ post r u.
  Proof.
    destruct u as [w s]. iDestruct 1 as (φ v [Ht Hφ]) "H".
    by iApply ("H" $! s with "[//] [//]").
  Qed.

  (* The inner and outer computations agree on the code table.
     Their data heaps can differ at every resumption. *)
  Lemma activation_split σ τ (outer inner : return_rule) r u :
    τ.(st_fntbl) = σ.(st_fntbl) ->
    via_activation σ (λ φ, inner (outer φ)) post r u -∗
    via_activation τ inner (via_activation σ outer post) r u.
  Proof.
    iIntros (Heq) "H". iDestruct "H" as (φ v [Ht Hnext]) "H".
    iExists (outer φ),v. iSplitR; first by iPureIntro; split; [congruence|done].
    iIntros (s Hs Houter). iExists φ,v. iFrame "H".
    iPureIntro. cbn [snd]. split; [congruence|done].
  Qed.
End Composition.
