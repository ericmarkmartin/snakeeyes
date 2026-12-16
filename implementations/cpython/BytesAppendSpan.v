From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import BufferAccess.
From SnakeEyes.CPython Require Import ByteArrayConcatFrame ByteArrayConcatGet ByteArrayConcatSpan
  BytesConcatFrame BytesAppendFrame.

Section Span.
  Context `{!refinedcG Σ}.
  Implicit Types (C : iProp Σ) (ys : list byte).

  (* The span includes a readable fraction of the bytes. The exporter
     recovers this fraction and runs release before handing C back. *)
  Definition ip_span e view ys C :=
    (∃ origin, ac_span view origin ys ∗
      (ac_span view origin ys -∗ ∀ Q : iProp Σ, (C -∗ Q) -∗ ip_release e view Q))%I.

  Definition ip_input e q ys C :=
    (loc_in_bounds q 0 ∗ ∀ view (yes no : iProp Σ), view_space view -∗
      (ip_span e view ys C -∗ yes) -∗ ac_acquire (bc_buffers e) q view yes no)%I.

  Lemma ip_close_span e view ys C Q :
    ip_span e view ys C -∗ (C -∗ Q) -∗ ip_release e view Q.
  Proof. iIntros "(%src & Hspan & Hclose) Hnext". by iApply ("Hclose" with "Hspan Hnext"). Qed.
End Span.
