From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Unary Branch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell InitFrame
  BytesNewFrame BytesStringCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* The diagnostic address is specific to this entry. Its literal is
   "byte string is too long", unlike the sized constructor's literal. *)
Definition bytes_string_body d scan :=
  impl_PyBytes_FromString (bn_type d) (bn_overflow d) (bn_runtime d)
    (bn_overflow_msg d) (bn_oom d) (bn_set d) (bn_alloc d)
    (init_variable (bn_init d)) (bn_empty d) (bn_copy d) (bn_hash d) scan.

Definition bytes_string_blocks d scan (a b c : loc) :=
  subst_stmt [("str",val_of_loc a); ("size",val_of_loc b); ("op",val_of_loc c)] <$>
    f_code (bytes_string_body d scan).

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition bytes_string_post a b c Φ v :=
    (a ↦|void*| ∗ b ↦|it_layout u64| ∗ c ↦|void*| ∗ Φ v)%I.

  Lemma wp_bytes_string_frame d api scan src Φ :
    fntbl_entry api (bytes_string_body d scan) -∗
    (∀ a b c, pointer_word a src -∗ b ↦|it_layout u64| -∗ c ↦|void*| -∗
      WPs Goto "#0" {{ bytes_string_blocks d scan a b c, bytes_string_post a b c Φ }}) -∗
    WP call_ptr api src {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody". iApply (wp_call (val_of_loc api) [val_of_loc src] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length. constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|b [|c [|? ?]]]; try discriminate.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Hb & Hc & _)".
      iExists (bytes_string_post a b c Φ). iSplitL.
      + by iApply ("Hbody" with "[$Ha] Hb Hc").
      + iIntros (r) "(Ha & Hb & Hc & Hpost)". simpl. by iFrame.
  Qed.

  Lemma wps_bytes_string_return a b c src n p Q Φ :
    pointer_word a src -∗ integer_field b u64 (Z.of_nat n) -∗ pointer_word c p -∗
    Φ (val_of_loc p) -∗
    WPs Return (UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val c))) {{ Q, bytes_string_post a b c Φ }}.
  Proof.
    iIntros "Ha Hb [%Hc Hc] Hnext". wps_bind. iApply wp_operand.
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext. iApply wps_return.
    iPoseProof (forget_word with "Ha") as "Ha".
    iPoseProof (forget_integer with "Hb") as "Hb".
    iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc". by iFrame.
  Qed.
End Frame.
