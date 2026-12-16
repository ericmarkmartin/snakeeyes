From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Branch.
From SnakeEyes.CPython Require Import Fields CapsuleCode CapsuleCheck CapsuleRead.

Local Open Scope string_scope.

Section Observe.
  Context `{!refinedcG Σ}.

  Definition observation_entries e ctx payload : iProp Σ :=
    (capsule_checks e ∗ ∃ msg wrong invalid matches strcmp,
      fntbl_entry ctx (cap_getter CapContext msg (cap_check e)) ∗
      fntbl_entry payload (cap_pointer_body e wrong invalid matches) ∗
      fntbl_entry matches (impl_name_matches strcmp))%I.

  Definition observation_data mode e p x cell : iProp Σ :=
    (legal_at mode e p x ∗ cap_word mode p "context" cell ∗
      cap_word mode p "name" NULL_loc)%I.

  (* The observer obtains both borrowed addresses by running the actual
     getters. The NULL name test short-circuits without a string read.
     Preserve every word, even when the caller must reclaim the capsule. *)
  Lemma wp_observation_data mode e ctx payload p x cell :
    observation_entries e ctx payload -∗ observation_data mode e p x cell -∗
    WP call_ptr ctx p {{ c, ⌜c = val_of_loc cell⌝ ∗
      WP call_pair payload p NULL_loc {{ q, ⌜q = val_of_loc x⌝ ∗
        observation_data mode e p x cell }} }}.
  Proof.
    iIntros "[#Hcheck Hentries] (Hlegal & Hctx & Hname)".
    iDestruct "Hentries" as (msg wrong invalid matches strcmp) "(#Hget & #Hptr & #Hcmp)".
    iPoseProof (read_cap_getter_at mode e ctx CapContext msg p x cell with "Hget Hcheck") as "#Hctx_read".
    iApply ("Hctx_read" with "[$Hlegal $Hctx]").
    iIntros "[Hlegal Hctx]". iSplit; first done.
    iPoseProof (read_cap_null_name matches strcmp NULL_loc with "Hcmp []") as "#Hnull".
    { iModIntro. iApply wp_if_precond_null. }
    iEval (rewrite bool_decide_true //) in "Hnull".
    iPoseProof (read_cap_pointer_at mode e payload wrong invalid matches p x NULL_loc
      NULL_loc emp%I with "Hptr Hcheck Hnull") as "#Hpayload".
    iApply ("Hpayload" with "[$Hlegal $Hname]").
    iIntros "(Hlegal & Hname & _)". by iFrame.
  Qed.
End Observe.
