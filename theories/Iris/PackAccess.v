From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Indexed Construction SequenceStorage
  BuilderProfile RepeatCall.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles Reference Array OptionalObject
  BuilderState BuilderArray PackState.

Section Access.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty : Id.
  Local Notation view := (arrays (builder_model policy)).
  Local Notation state := (packing_state policy γ η ρ empty).
  Local Notation receiver := (graph_handle γ).
  Local Notation same := (@eq (option Id)).
  Local Notation alive := (λ w, live (sequence_heap w)).
  Local Notation addr := (λ _ : sequence_world Id, @id Id).

  (* No read or reference operation spends the root of the cached
     empty tuple, even if the returned element is that same object. *)
  Lemma packed_borrow kind :
    ⊢ read_spec view state receiver receiver (@eq Z) same alive addr kind false
      (builder_borrow policy γ η ρ kind).
  Proof.
    iIntros "!>" (p i xs x w n Hi Hxs) "Hp [Hw Hempty]".
    iPoseProof (builder_borrow_spec policy γ η ρ kind) as "#Hspec".
    iPoseProof ("Hspec" $! p i xs x w n with "[//] [//] Hp Hw") as "H".
    iApply (run_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hresult) "[Hv Hw]".
    iExists out, after. by iFrame.
  Qed.

  Lemma packed_promote :
    ⊢ promote_spec state same receiver alive addr (graph_pin γ).
  Proof.
    iIntros "!>" (v obj w err Hv) "[Hw Hempty]".
    iPoseProof (builder_promote_spec policy γ η ρ) as "#Hspec".
    iPoseProof ("Hspec" $! v obj w err with "[//] Hw") as "H".
    iApply (run_wand with "H"). iIntros (r) "[Hr Hw]". by iFrame.
  Qed.

  Lemma packed_drop :
    ⊢ release_spec state same receiver no_change (graph_drop γ).
  Proof.
    iIntros "!>" (v obj w err) "Href [Hw Hempty]".
    iAssert (graph_reference γ obj v) with "[Href]" as "Href"; first done.
    iEval (rewrite reference_exact) in "Href". iDestruct "Href" as "[-> Hx]".
    iPoseProof (run_builder_drop policy γ η ρ w err obj with "Hx Hw") as "H".
    iApply (run_wand with "H"). iIntros (_) "Hw". iExists w.
    iFrame. by destruct obj.
  Qed.
End Access.
