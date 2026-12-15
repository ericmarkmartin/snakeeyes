From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Indexed Sequence KeyedTemporary.
From SnakeEyes.Iris Require Import Temporary.
From SnakeEyes.CAPI Require Import Binary CString Reference Sequence.
From SnakeEyes.Examples.Sequence Require Import Code Proof.

Section Repeated.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable ops : sequence_ops W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.

  Lemma wp_fast_twice_at client api drop p q x msg w out mid after :
    effect_at (fast ops x msg) w out mid ->
    (match out with
    | Returned y => forall last, release y None mid last <-> last = after
    | Raised _ => after = mid
    end) ->
    fntbl_entry client (impl_client_fast_twice api drop) -∗
    fast_spec ops runtime receiver owned api -∗
    decref_spec runtime owned release drop -∗ object_loan receiver owned wp_if_precond -∗
    receiver p x -∗ cstring q msg -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ cstring q msg ∗
      new_ref_result runtime owned out after v }}.
  Proof.
    iIntros (Hfirst Hdrop) "Hfn Hapi Hrelease Hloan Hp Hq Hw".
    iPoseProof (wp_fast_twice_client ops runtime receiver owned release
      client api drop p q x msg w with "Hfn Hapi Hrelease Hloan Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (r last Hstep) "H".
    by apply (twice_at ops release x msg w out mid after Hfirst Hdrop) in Hstep as [-> ->].
  Qed.

  (* Observational equality with the one-call contract requires the
     temporary release on an exact result to leave the world unchanged. *)
  Lemma wp_fast_twice_spec client api drop :
    (forall y mid last, fast_input ops mid y = true ->
      (release y None mid last <-> last = mid)) ->
    fntbl_entry client (impl_client_fast_twice api drop) -∗
    fast_spec ops runtime receiver owned api -∗
    decref_spec runtime owned release drop -∗ object_loan receiver owned wp_if_precond -∗
    fast_spec ops runtime receiver owned client.
  Proof.
    intros Hdrop. iIntros "#Hfn #Hapi #Hrelease #Hloan !>" (p q x msg w) "Hp Hq Hw".
    iPoseProof (wp_fast_twice_client ops runtime receiver owned release
      client api drop p q x msg w with "Hfn Hapi Hrelease Hloan Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(Hp & Hq & H)". iFrame "Hq Hp".
    iDestruct "H" as (r last Hstep) "H". iExists r,last. iFrame.
    iPureIntro. by apply (fast_inert ops release x msg w r last Hdrop).
  Qed.
End Repeated.


From SnakeEyes.Runtime Require Import EffectProgram Length Collections SequenceIterator
  ListConversion MappingOutput FastInput ConversionProgram ConversionDispatch HintExample
  ArrayResize ArrayDrainExample ArrayClient ArrayEnd ArrayExecution ArrayOrder ArrayAvailable
  ConversionExample.

Section Iterables.
  Context `{!refinedcG Σ}.
  Variable base : collection_model world obj obj.
  Variable ops : sequence_ops world obj obj.
  Variable runtime : world -> option obj -> iProp Σ.
  Variable receiver owned : loc -> obj -> iProp Σ.
  Local Notation inert := (released (λ (_ : obj) (_ : option obj) (w : world), w)).
  Local Notation profile f n err := (fast_profile base ops f n err).

  Lemma wp_iterable_twice n client api drop p q xs msg :
    fntbl_entry client (impl_client_fast_twice api drop) -∗
    fast_spec (profile Available n None) runtime receiver owned api -∗
    decref_spec runtime owned inert drop -∗ object_loan receiver owned wp_if_precond -∗
    receiver p Source -∗ cstring q msg -∗ runtime (start xs) None -∗
    WP call_pair client p q {{ v, receiver p Source ∗ cstring q msg ∗ ∃ y after,
      optional_ref owned (Some y) v ∗ runtime after None ∗
      ⌜Indexed.contents (arrays (observer base)) ListPayload after y = Some xs ∧
        input after = []⌝ }}.
  Proof.
    iIntros "Hfn Hapi Hrelease Hloan Hp Hq Hw".
    destruct (exact_output n ListPayload (start xs) base) as (y & after & Hrun & Hout & He & _).
    have Hfirst := ConversionExample.fast_at base ops Available n None Source msg (start xs).
    rewrite ConversionExample.borrowed Hrun in Hfirst.
    iPoseProof (wp_fast_twice_at (profile Available n None) runtime receiver owned inert
      client api drop p q Source msg (start xs) (Returned y) after after Hfirst ltac:(by intros)
      with "Hfn Hapi Hrelease Hloan Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iExists y,after. iDestruct "H" as "[$ $]". iPureIntro. by split.
  Qed.

  (* The first call can fail before acquiring a temporary. In this case
     even an arbitrary effectful release relation is admissible. *)
  Lemma wp_no_temporary n err release client api drop p q xs msg :
    fntbl_entry client (impl_client_fast_twice api drop) -∗
    fast_spec (profile Available n (Some err)) runtime receiver owned api -∗
    decref_spec runtime owned release drop -∗ object_loan receiver owned wp_if_precond -∗
    receiver p Source -∗ cstring q msg -∗ runtime (start xs) None -∗
    WP call_pair client p q {{ v, receiver p Source ∗ cstring q msg ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime (start xs) (Some (if matches err then Other else err)) }}.
  Proof.
    have Hfirst := ConversionExample.fast_at base ops Available n (Some err) Source msg (start xs).
    rewrite initial_error in Hfirst.
    exact (wp_fast_twice_at (profile Available n (Some err)) runtime receiver owned release
      client api drop p q Source msg (start xs) (Raised (if matches err then Other else err))
      (start xs) (start xs) Hfirst eq_refl).
  Qed.
End Iterables.
