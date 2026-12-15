From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Number Length ContainerSize
  Mutation HashProbe SetAdd SetRemoval SetStorage LinearSet LinearAdd LinearRemoval KeyedSize SetCount.
Require SnakeEyes.Runtime.ProbeOverride SnakeEyes.Runtime.SetOverride SnakeEyes.Runtime.SetLayout
  SnakeEyes.Runtime.SetGrowth SnakeEyes.Runtime.GraphTuple.
From SnakeEyes.CAPI Require Import Unary Binary Size ContainerSize Mutation KeyedSize.
From SnakeEyes.Examples.Mutation Require Import Code Proof.

Section Linear.
  Context `{!refinedcG Σ, Countable Id} {limit : Z}.
  Variable runtime : set_world Id -> option Id -> iProp Σ.
  Variable receive : loc -> Id -> iProp Σ.
  Variable common : hash_value limit.
  Variables target negative exc : Id.
  Local Notation m := (model common target negative exc).
  Local Notation good := (valid common target).
  Local Notation maximum := (max_int ssize_t).
  Local Notation view := (sizes maximum (Id := Id)).
  Local Notation read := (container_size_spec view runtime receive SetEntries).

  Lemma wp_count_insert client update count p q w x key :
    good w x -> add_count w x key <= maximum ->
    fntbl_entry client (impl_client_set_add_size update count) -∗
    set_add_spec runtime receive m update -∗ read count -∗
    receive p x -∗ receive q key -∗ runtime w None -∗
    WP call_pair client p q {{ v, ⌜val_to_Z v ssize_t = Some (add_count w x key)⌝ ∗
      receive p x ∗ receive q key ∗ runtime (inserted common w x key) None }}.
  Proof.
    iIntros (Hgood Hbound) "Hfn Hput Hcount Hp Hq Hw".
    destruct (add_measure maximum common target negative exc w x key Hgood Hbound)
      as [Hview [n [Hn Hexact]]].
    iPoseProof (wp_add_size runtime receive view m client update count p q x key w Hgood Hview
      with "Hfn Hput Hcount Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out after Hv Hrun) "($ & $ & Hw)".
    apply Hexact in Hrun as [-> ->]. iFrame. by rewrite -Hn.
  Qed.

  Lemma wp_count_discard client update count p q w x key :
    good w x -> cardinal w x <= maximum ->
    fntbl_entry client (impl_client_set_discard_size update count) -∗
    key_spec runtime receive m DiscardKey update -∗ read count -∗
    receive p x -∗ receive q key -∗ runtime w None -∗
    WP call_pair client p q {{ v, ⌜val_to_Z v ssize_t = Some (discard_count w x key)⌝ ∗
      receive p x ∗ receive q key ∗ runtime (discarded w x key) None }}.
  Proof.
    iIntros (Hgood Hbound) "Hfn Hremove Hcount Hp Hq Hw".
    destruct (discard_measure maximum common target negative exc w x key Hgood Hbound)
      as [Hview [n [Hn Hexact]]].
    iPoseProof (wp_discard_size runtime receive view m client update count p q x key w Hgood Hview
      with "Hfn Hremove Hcount Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out after Hv Hrun) "($ & $ & Hw)".
    apply Hexact in Hrun as [-> ->]. iFrame. by rewrite -Hn.
  Qed.
End Linear.

Section Equality.
  Import ProbeOverride.
  Context `{!refinedcG Σ}.
  Variable runtime : world -> option failure -> iProp Σ.
  Variable receive : loc -> nat -> iProp Σ.
  Variable backend : set_backend world nat failure.
  Local Notation m := (SetOverride.model backend).

  Definition actual : container_view world nat (max_int ssize_t) :=
    λ kind, match kind with
    | SetEntries => λ w x, GraphTuple.checked_count (max_int ssize_t)
        (members (contents probes SetTable w x))
    | _ => λ _ _, None
    end.

  (* A successful add can report size zero if the equality callback
     removed the key that the insertion accepted. *)
  Lemma wp_removed_in_equality client update count p q :
    fntbl_entry client (impl_client_set_add_size update count) -∗
    set_add_spec runtime receive m update -∗
    container_size_spec actual runtime receive SetEntries count -∗
    receive p 2%nat -∗ receive q 4%nat -∗ runtime (start RemoveEntry) None -∗
    WP call_pair client p q {{ v, ⌜val_to_Z v ssize_t = Some 0⌝ ∗
      receive p 2%nat ∗ receive q 4%nat ∗ runtime (SetOverride.final RemoveEntry) None }}.
  Proof.
    iIntros "Hfn Hput Hcount Hp Hq Hw".
    have Hzero : ∃ n, actual SetEntries (SetOverride.final RemoveEntry) 2%nat = Some n /\
        length_Z n = 0 by eexists.
    destruct Hzero as [n [Hcount Hn]].
    have [Hview Hexact] := measure_at actual SetEntries (add_key m) 2%nat 4%nat _ tt _ n
      (proj1 (SetOverride.success_after_removal backend)) Hcount.
    iPoseProof (wp_add_size runtime receive actual m client update count p q 2%nat 4%nat
      (start RemoveEntry) eq_refl Hview with "Hfn Hput Hcount Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out after Hv Hrun) "($ & $ & Hw)".
    apply Hexact in Hrun as [-> ->]. iFrame. by rewrite -Hn.
  Qed.
End Equality.

Section Failure.
  Context `{!refinedcG Σ}.
  Variable runtime : SetLayout.state -> option SetLayout.failure -> iProp Σ.
  Variable receive : loc -> nat -> iProp Σ.
  Local Notation m := SetLayout.model.
  Local Notation x := SetLayout.receiver.

  (* An unusable view suffices here. The failed resize retains the
     linked key but never calls the second entry point. *)
  Definition unavailable : container_view SetLayout.state nat (max_int ssize_t) :=
    λ _ _ _, None.

  Lemma wp_linked_failure client update count p q :
    fntbl_entry client (impl_client_set_add_size update count) -∗
    set_add_spec runtime receive m update -∗
    receive p x -∗ receive q 1004%nat -∗ runtime SetGrowth.four None -∗
    WP call_pair client p q {{ v, ⌜val_to_Z v ssize_t = Some (-1)⌝ ∗
      receive p x ∗ receive q 1004%nat ∗ runtime SetGrowth.failed (Some SetLayout.OutOfMemory) }}.
  Proof.
    iIntros "Hfn Hput Hp Hq Hw".
    have [Hview Hexact] := measure_error unavailable SetEntries (add_key m) x 1004%nat _ _ _
      SetGrowth.resize_error.
    iPoseProof (wp_add_size runtime receive unavailable m client update count p q x 1004%nat
      SetGrowth.four eq_refl Hview with "Hfn Hput [] Hp Hq Hw") as "H".
    { iIntros "!>" (p' obj w n Hfalse). discriminate. }
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out after Hv Hrun) "($ & $ & Hw)".
    apply Hexact in Hrun as [-> ->]. by iFrame.
  Qed.
End Failure.
