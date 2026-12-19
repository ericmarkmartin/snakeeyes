From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativeFraming.
From SnakeEyes.CPython Require Import VectorServices VectorImage VectorProbe DispatchLookup.

(* Instantiate the dispatcher's lookup obligation with actual object
   bytes. Entry into each outer frame extends the original image. *)
Lemma image_ready c σ p target b d copy t flags off vf vo :
  probe_link (lookup_at c) b d copy σ ->
  vector_image σ.(st_heap) p target t flags off vf vo ->
  lookup_ready c σ p target.
Proof.
  intros Hfn Himg. unfold lookup_ready. rewrite (proj1 Hfn).
  intros h Hg.
  exact (vector_probe_safe (lookup_at c) b d copy (entry_state σ h)
    p target t flags off vf vo Hfn (proj2 (proj2 Hg))
    (vector_image_grows _ _ _ _ _ _ _ _ _ Hg Himg)).
Qed.
