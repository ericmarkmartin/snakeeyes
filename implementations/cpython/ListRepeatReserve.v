From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Construction SequenceStorage.
From SnakeEyes.CPython Require Import Thread NoMemoryCode NoMemoryGuard NoMemoryApi
  GCTrackFrame ReserveState ReservePool ReserveHeap ListRepeatSlot.

Section Recovery.
  Context `{Countable Id, !refinedcG Σ}.
  Variable effects : sequence_effects Id loc.

  Definition repeat_exhausted (reserve : reserve_world -> option loc -> iProp Σ) l :=
    (□ ∀ w pool, reserve pool None -∗ WP Call (Val (rl_oom l)) []
      {{ _, ∃ next err, ⌜on_build_error effects AllocationFailed w err w⌝ ∗
        reserve next (Some err) }})%I.

  Variable o : oom_env.
  Variable g : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation reserve := (reserve_heap o g d t interp cls mt).

  (* Overflow reports the interpreter's selected reserve object. The
     sequence world, including the input row, remains untouched. *)
  Lemma repeat_from_reserve l helper xdec dec inc init :
    (∀ w pool, on_build_error effects AllocationFailed w (selected_error interp pool) w) ->
    fntbl_entry (rl_oom l) (impl_PyErr_NoMemory helper (get_thread g)) -∗
    reporter o helper xdec dec -∗ reserve_code o g d inc init -∗
    repeat_exhausted reserve l.
  Proof.
    intros Herror. iIntros "#Hapi #Hreport #Hcode !>" (w pool) "Hpool".
    iPoseProof "Hcode" as "[(_ & _ & _ & #Hget) _]".
    iPoseProof (wp__PyThreadState_GET reserve with "Hget []") as "#Hthread".
    { iApply reserve_thread_access. }
    iApply (wp_thread_forward with "Hapi Hthread Hpool"). iIntros "Hpool".
    iPoseProof (wp_report_reserve with "Hreport Hcode Hpool") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[_ Hpool]".
    iExists (consume_reserve pool), (selected_error interp pool).
    iSplit; first by iPureIntro; apply Herror. done.
  Qed.
End Recovery.
