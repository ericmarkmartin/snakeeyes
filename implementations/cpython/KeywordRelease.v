From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls VectorArguments VectorCall PackedArguments.
From SnakeEyes.CAPI Require Import Ternary Reference VectorCount.
From SnakeEyes.CPython Require Import CheckCall VectorDictFrame SlotTpCallModel
  KeywordProtocol KeywordArray.

Section Release.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable release : Id -> option E -> W -> W -> Prop.
  Variable dict : dict_symbols.

  (* One temporary owner per occurrence, followed by the names tuple.
     The release operation can reenter the runtime even on failure. *)
  Definition kw_dispose array names q bytes arg v :=
    (∀ last err, kw_array receiver address array names q bytes arg -∗ runtime last err -∗
      WP call_three (vk_free dict) array v names {{ _,
        ∃ after, ⌜drop_expanded release arg err last after⌝ ∗ runtime after err }})%I.

  (* Keep the saved C target and the original positional count. The
     helper that produced the array also supplies a one-shot disposer.
     In particular, releasing the array does not use the current
     contents of the source dictionary. *)
  Lemma kw_apply prepare check t fn p f array names q bytes arg v n w mid (Φ : val -> iProp Σ) :
    prepare w (Returned arg) mid -> Z.of_nat (positional_count arg.2) = n ->
    check_spec runtime owned t check -∗
    kw_callback m runtime receiver owned address fn p f mid arg array names q bytes -∗
    kw_dispose array names q bytes arg v -∗ receiver p f -∗
    kw_array receiver address array names q bytes arg -∗ runtime mid None -∗
    (∀ ret, receiver p f -∗
      object_post runtime owned (expanded_call prepare (expanded_vector m f) release w) ret -∗ Φ ret) -∗
    kw_invoke dict check t (fn_loc fn) p array names v n Φ.
  Proof.
    iIntros (Hprepare <-) "#Hcheck Hcall Hfree Hp Harray Hw Hnext".
    iIntros (u Hu).
    iApply (wp_wand with "(Hcall [] Hp Harray Hw)"); first done.
    iIntros (result) "(Hp & Harray & Hpost)".
    iDestruct "Hpost" as (out last Hstep) "Hnew".
    iDestruct (st_keep_result runtime owned with "Hnew") as "(%Hptr & Hw & Hrestore)".
    iSplit; first done. iApply (wp_wand with "(Hfree Harray Hw)").
    iIntros (ignored) "Hpost". iDestruct "Hpost" as (after Hrelease) "Hw".
    iApply (wp_wand with "(Hcheck (Hrestore Hw))").
    iIntros (v') "[-> Hnew]". iApply ("Hnext" with "Hp").
    iExists out, after. iFrame. iPureIntro. by eapply expanded_invoke; eassumption.
  Qed.
End Release.
