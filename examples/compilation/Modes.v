From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Text Compilation CacheProgram
  CompilerStages CompilerModes CompilerAgreement.
From SnakeEyes.Iris Require Import Contract Ownership CountedTransition RegisteredResult
  PrivateReply ScalarLoan Publication Realization Compilation CompilerProgram CompilerModes
  CompilerAgreement.
From SnakeEyes.CAPI Require Import AsciiConversion Reference Compilation CompilerModes.
From SnakeEyes.Examples.Compilation Require Import Code Proof.

Section Modes.
  Context `{!refinedcG Σ, Countable Id} {S T : Type}.
  Variable c : CompilerModes.callbacks S Id T.
  Variable runtime : world S Id -> option Id -> iProp Σ.
  Variable owned : loc -> Id -> iProp Σ.
  Variable client api : loc.
  Local Notation choices := (CompilerModes.counted c).
  Local Notation model := (CompilerModes.public c).
  Local Notation callback := (CompilerModes.run c).

  Definition services :=
    (fntbl_entry client (impl_client_compile api) ∗ compact choices runtime owned api)%I.

  Definition reply rs out t :=
    new_ref_result runtime owned out (t,register rs (issued Some out)).

  Theorem wp_outcome flag kind p q (a : inputs) s rs out t :
    mode flag kind -> callback kind a s = (out,t) ->
    services -∗ name p a.1 -∗ name q a.2 -∗ runtime (s,rs) None -∗
    WP call_compile client (p,q,flag) {{ v,name p a.1 ∗ name q a.2 ∗ reply rs out t v }}.
  Proof.
    iIntros (Hv Hrun) "[Hfn Hapi] Hp Hq Hw". destruct a as [raw file].
    iPoseProof (wp_compile_modes runtime owned choices client api with "Hfn Hapi") as "Hapi".
    iPoseProof (wp_selected choices runtime owned client flag kind p q raw file (s,rs) Hv
      with "Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[[$ $] Hr]".
    iDestruct "Hr" as (r last Hstep) "H".
    apply (selected_exact c _ _ _ _ _ _ Hrun) in Hstep as [-> ->]. done.
  Qed.

  (* No hypothesis that the filename, audit or parser succeeded is
     required. On these modes the ordinary root balance is exact. *)
  Corollary wp_rejected flag kind p q raw file s rs :
    mode flag kind -> kind = None ∨ kind = Some Signature ->
    services -∗ name p raw -∗ name q file -∗ runtime (s,rs) None -∗
    WP call_compile client (p,q,flag) {{ v,name p raw ∗ name q file ∗
      optional_ref owned None v ∗ ∃ e t,⌜callback kind (raw,file) s = (Raised e,t)⌝ ∗
        runtime (t,rs) (Some e) }}.
  Proof.
    iIntros (Hv Hkind) "Hcall Hp Hq Hw".
    destruct (CompilerModes.fails c kind (raw,file) s Hkind) as (e & t & Hrun).
    iPoseProof (wp_outcome flag kind p q _ s rs _ _ Hv Hrun with "Hcall Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & [$ Hw])". iExists e,t. by iFrame.
  Qed.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation store := (CountedTransition.counted γ pool η).
  Local Notation result := (returned γ pool η).
  Local Notation public_state := (private_roots γ pool η).
  Local Notation logical := (CompilerAgreement.logical c pool γ η CAPI.CompilerModes.decode).
  Local Notation chars := (logical_handle (scalar (Σ:=Σ) (A:=text))).

  (* A single dispatch binding also accepts the very same selector
     values as the C service. Only the flag uses a Caesium value. *)
  Lemma logical_implementation {A} (m : compiler S A Id Id T) :
    stages c m -> supported c pool ->
    ⊢ compile_spec m public_state chars mode logical.
  Proof.
    intros Hfit Hs. rewrite projection.
    iApply (CompilerModes.refine model public_state chars mode _ logical
      (λ k a,CompilerAgreement.specialize c m k a Hfit)).
    iApply (CompilerAgreement.logical_ok c pool γ η mode CAPI.CompilerModes.decode Hs decode_mode).
  Qed.

  Lemma realize : realizable logical.
  Proof. exact (CompilerAgreement.realize_logical c pool γ η CAPI.CompilerModes.decode). Qed.

  Theorem wp_both flag kind p q (a : inputs) s rs other out t :
    mode flag kind -> supported c pool -> callback kind a s = (out,t) ->
    services -∗ name p a.1 -∗ name q a.2 -∗ runtime (s,rs) None -∗ store s other None -∗
    WP call_compile client (p,q,flag) {{ v,name p a.1 ∗ name q a.2 ∗ reply rs out t v ∗
      result other out t }}.
  Proof.
    iIntros (Hv Hsafe Hrun) "Hservices Hp Hq Hw Hg".
    iMod (CompilerProgram.execute (CompilerModes.select c kind) pool γ η scalar a s other out t
      (Hsafe kind) Hrun with "[] Hg") as "[_ Hr]"; first done.
    iPoseProof (wp_outcome flag kind p q a s rs out t Hv Hrun
      with "Hservices Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $)". by iFrame.
  Qed.

  (* The graph can also relinquish its returned root. The C caller's
     result is independent and retains its ordinary ownership. *)
  Corollary wp_graph_closed flag kind p q (a : inputs) s rs other out t :
    mode flag kind -> supported c pool -> callback kind a s = (out,t) ->
    services -∗ name p a.1 -∗ name q a.2 -∗ runtime (s,rs) None -∗ store s other None -∗
    WP call_compile client (p,q,flag) {{ v,name p a.1 ∗ name q a.2 ∗ reply rs out t v ∗
      store (close_with (CompilerModes.drop c) out t) other (pending out) }}.
  Proof.
    iIntros (Hv Hsafe Hrun) "Hservices Hp Hq Hw Hg".
    iPoseProof (wp_both flag kind p q a s rs other out t Hv Hsafe Hrun
      with "Hservices Hp Hq Hw Hg") as "H".
    iApply wp_fupd. iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & Hr)".
    by iApply (release_with γ pool η (CompilerModes.drop c) other out t with "Hr").
  Qed.
End Modes.
