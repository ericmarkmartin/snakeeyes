From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import UnicodeModifiable UnicodeWriteFrame UnicodeWrite
  UnicodeMutable UnicodePrivateFailure.
From SnakeEyes.Examples.WriteEqual Require Import Code Body.

Local Open Scope Z_scope.

Section Failure.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ).

  (* Neither the body of the equality routine nor readable bytes at q
     are needed. The client preserves the diagnostic and original row. *)
  Theorem wp_write_equal_failure client equal store e m links p iv cv q nv i ch n
      c flags data why P :
    val_to_Z iv i64 = Some i -> val_to_Z cv u32 = Some ch -> val_to_Z nv i64 = Some n ->
    private_problem c data i ch = Some why ->
    fntbl_entry client (impl_client_write_equal equal store) -∗
    write_entries e m links store c -∗ mutable_text p (mo_base m) c flags data -∗
    write_report e why P -∗
    WP write_equal client p iv cv q nv {{ v,
      ⌜val_to_Z v i32 = Some (-1)⌝ ∗ mutable_text p (mo_base m) c flags data ∗ P }}.
  Proof.
    iIntros (Hi Hch Hn Hwhy) "Hfn Hentries Hrow Hreport".
    iApply (wp_write_equal _ _ _ _ _ _ _ _ _ _ _ _ Hi Hch Hn with "Hfn").
    iPoseProof (wp_write_private_failure _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Hi Hch Hwhy with "Hentries Hrow Hreport") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[%Hv HP]". iRight. by iFrame.
  Qed.
End Failure.
