From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  ReturnObject ReturnUpdate FrameTyping Framing FramedReturn ListPop RelativeIndex RelativePop.

Section Continue.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id),
    !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id)}.
  Variable limit : Z.
  Variable fault : Id.
  Variable fallible : bool.
  Variable γ : object_names.
  Variable η δ ε : gname.
  Local Notation active := (relative_model limit fault fallible).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation caller := (typed active γ ε objects aux).
  Local Notation linked := (linked_typed active γ δ ε objects aux).
  Local Notation env := (environment Σ (sequence_state Id) Id).
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable items : list Id.
  Variable n : Z.
  Variable k : option length_slot.
  Local Notation i := (pop_index (length items) n).
  Local Notation changed := (without_item items i).
  Local Notation row xs w := (sequence_type γ η header ListPayload xs k w x).
  Local Notation source := (initial γ η x header ListPayload items k).

  (* The continuation may depend on the identity selected from the old
     payload. On either error it is bypassed, and a framed permission
     stays with the original list contents. *)
  Theorem pop_then (R : iProp Σ) next (Q : postcondition Σ (sequence_state Id) Id) :
    (∀ y, at_index items i = Some y ->
      ∃ Δ : env, names Δ = [y] ∧ caller Δ next Q ∧
        ∀ w, row changed w -∗ R -∗ evidence Δ w) ->
    (at_index items i = None ∨ fallible = true ->
      ∀ w, row items w -∗ R -∗ Q w (Raised fault)) ->
    linked (with_resource R source) (relative_pop n) next Q.
  Proof.
    intros Hcontinue Herror. eapply call_with_resource; first done.
    - exact (relative_pop_typed limit fault fallible x header items n Σ k γ η δ).
    - iIntros (w y) "Hw [%Hout Hrow] HR".
      destruct Hout as [Hout|[_ Hbad]]; last done. rewrite /item_result in Hout.
      destruct (at_index items i) as [z|] eqn:Hy; last done. injection Hout as <-.
      destruct (Hcontinue y eq_refl) as (Δ & Hnames & Htyped & Henv).
      iExists Δ. iFrame "Hw". iSplit; first done. iSplit; first done.
      by iApply (Henv with "Hrow HR").
    - iIntros (w e) "[%Hout Hrow] HR".
      have [-> Hfail] : e = fault ∧ (at_index items i = None ∨ fallible = true).
      { rewrite /pop_outcome /item_result in Hout.
        destruct (at_index items i); naive_solver. }
      by iApply (Herror Hfail with "Hrow HR").
  Qed.
End Continue.
