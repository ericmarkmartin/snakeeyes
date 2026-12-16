From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result VectorCall VectorCases ObjectArguments ArgumentAliases.
From SnakeEyes.Iris Require Import ArgumentList ArgumentAliases.
From SnakeEyes.CAPI Require Import Reference BuildValue VariadicCalls ObjectArguments.
From SnakeEyes.Examples.VariadicCalls Require Import Proof Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable runtime : vector_world -> option vector_error -> iProp Σ.
  Variable receive owned : loc -> nat -> iProp Σ.
  Variable client api p name : loc.

  Local Notation objects := (sentinel_api vm runtime receive owned).
  Local Notation ref := (live receive).
  Local Notation loans c := (borrowed_list ref (inputs p name c)).
  Definition body c := match c with Echo => impl_client_two api | _ => impl_client_method api end.

  Theorem wp_alias c :
    fntbl_entry client (body c) -∗ objects (alias_kind c) 3 api -∗
    loans c -∗ runtime (initial_call c) None -∗
    WP without_sentinel client (words p name c).*1 {{ out,
      loans c ∗ new_ref_result runtime owned (alias_result c) (final_call c) out }}.
  Proof.
    iIntros "#Hfn #Hapi Hl Hw".
    iApply (wp_known vm runtime receive owned (alias_kind c) 3 client
      (words p name c) (inputs p name c) _ _ _ with "[] Hl Hw").
    - by destruct c.
    - apply words_covered.
    - rewrite actual_words. apply alias_allowed.
    - rewrite actual_words. apply alias_trace.
    - destruct c.
      + by iApply (wp_vector_two vm runtime receive owned with "Hfn Hapi").
      + by iApply (wp_vector_method vm runtime receive owned with "Hfn Hapi").
      + by iApply (wp_vector_method vm runtime receive owned with "Hfn Hapi").
  Qed.

  Corollary wp_echo :
    fntbl_entry client (impl_client_two api) -∗ objects FunctionEntry 3 api -∗
    ref p 4%nat -∗ runtime (initial_call Echo) None -∗
    WP without_sentinel client [p;p;p] {{ out, ref p 4%nat ∗
      optional_ref owned (Some 4%nat) out ∗ runtime (final_call Echo) None }}.
  Proof.
    iIntros "Hfn Hapi Hp Hw".
    iPoseProof (wp_alias Echo with "Hfn Hapi [Hp] Hw") as "H"; first by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "[[$ _] [$ $]]".
  Qed.

  Corollary wp_lookup (mode : vector_mode) :
    fntbl_entry client (impl_client_method api) -∗ objects MethodEntry 3 api -∗
    ref p 6%nat -∗ ref name 9%nat -∗ runtime (before_vector mode) None -∗
    WP without_sentinel client [p;name;p] {{ out, ref p 6%nat ∗ ref name 9%nat ∗
      new_ref_result runtime owned (alias_result (Initial mode)) (final_call (Initial mode)) out }}.
  Proof.
    iIntros "Hfn Hapi Hp Hn Hw".
    iPoseProof (wp_alias (Initial mode) with "Hfn Hapi [Hp Hn] Hw") as "H"; first by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "[[$ [$ _]] $]".
  Qed.

  Corollary wp_rebound :
    fntbl_entry client (impl_client_method api) -∗ objects MethodEntry 3 api -∗
    ref p 6%nat -∗ ref name 9%nat -∗ runtime (final_call (Initial VectorSuccess)) None -∗
    WP without_sentinel client [p;name;p] {{ out, ref p 6%nat ∗ ref name 9%nat ∗
      optional_ref owned (Some 6%nat) out ∗ runtime (final_call Rebound) None }}.
  Proof.
    iIntros "Hfn Hapi Hp Hn Hw".
    iPoseProof (wp_alias Rebound with "Hfn Hapi [Hp Hn] Hw") as "H"; first by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "[[$ [$ _]] [$ $]]".
  Qed.
End Clients.
