From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Mutation SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import NoMemoryGuard GCTrackFrame ReserveState ReservePool
  ListRuntime ListAppendApi.

Local Open Scope Z_scope.

Section Alias.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable o : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Variable effects : sequence_effects Id loc.
  Local Notation pool := (at_pool token γ η ptr outside resident o c d t interp cls mt).

  (* The protected set records a liveness obligation on the runtime.
     Extending it temporarily does not mint another reference. The
     physical counts and the client root multiset stay unchanged. *)
  Lemma list_protect rw x w err :
    live (sequence_heap w) x -> pool rw w err -∗
    at_pool token γ η ptr outside (λ z, (resident z ∨ z = x)%type) o c d t interp cls mt rw w err.
  Proof.
    iIntros (Hx) "H". iDestruct "H" as (roots actual Hr) "H".
    iExists roots, actual. iFrame. iPureIntro. intros z [Hz| ->]; last done. by apply Hr.
  Qed.

  Lemma list_unprotect rw x w err :
    at_pool token γ η ptr outside (λ z, (resident z ∨ z = x)%type) o c d t interp cls mt rw w err -∗
    pool rw w err.
  Proof.
    iIntros "H". iDestruct "H" as (roots actual Hr) "H".
    iExists roots, actual. iFrame. iPureIntro. intros z Hz. apply Hr. by left.
  Qed.

  Lemma alias_success x w h xs after :
    payloads w !! x = Some (h, Published ListPayload xs) ->
    append_call (storage_arrays effects) x xs w x (Returned tt) after ->
    after = put_payload w x h (Published ListPayload (xs ++ [x])).
  Proof.
    intros Hx Hcall. inversion Hcall as [last [[h' [ys [Hy [_ Hlast]]]] _]|]; subst.
    rewrite Hx in Hy. injection Hy as <- <-. by rewrite insert_at_end.
  Qed.

  (* Both occurrences of the list are protected by its stored row.
     A failed allocation restores its count and contents, and selects
     the exception from exactly the pool passed to the call. *)
  Theorem wp_alias_append env e api x w h xs rw :
    payloads w !! x = Some (h, Published ListPayload xs) ->
    list_append_code token o c d env e api -∗ pool rw w None -∗
    WP call_pair api (ptr x) (ptr x) {{ v,
      (⌜val_to_Z v i32 = Some 0⌝ ∗ pool rw (put_payload w x h (Published ListPayload (xs ++ [x]))) None) ∨
      (⌜val_to_Z v i32 = Some (-1)⌝ ∗ pool (consume_reserve rw) w (Some (selected_error interp rw))) }}.
  Proof.
    iIntros (Hx) "Hcode Hw".
    iAssert (⌜live (sequence_heap w) x⌝)%I as %Hlive.
    { iDestruct "Hw" as (roots actual _) "[(%Hconsistent & _) _]".
      iPureIntro. eexists. by apply Hconsistent. }
    iPoseProof (list_protect rw x _ _ Hlive with "Hw") as "Hw".
    iPoseProof (wp_append_pool token γ η ptr outside (λ z, (resident z ∨ z = x)%type)
      o c d t interp cls mt effects env e api (ptr x) (ptr x) x x xs w rw
      (public_contents _ _ _ _ _ _ Hx) with "Hcode [] [] Hw") as "Hcall".
    - iSplit; first done. iRight. by iPureIntro; right.
    - iSplit; first done. iRight. by iPureIntro; right.
    - iApply (wp_wand with "Hcall"). iIntros (v) "(_ & _ & [[%Hv H]|[%Hv Hw]])".
      + iDestruct "H" as (after Hdone) "Hw".
        have -> := alias_success _ _ _ _ _ Hx Hdone.
        iLeft. iSplit; first done. by iApply (list_unprotect with "Hw").
      + iRight. iSplit; first done. by iApply (list_unprotect with "Hw").
  Qed.
End Alias.
