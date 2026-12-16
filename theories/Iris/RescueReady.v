From Stdlib Require Import ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result Objects CheckGraph WeakStorage CacheProgram
  CacheScene ImportSurface ImportRunner ImportScene ByteImportRunner ByteImportScene ByteLifetime
  ImportRescue RescueGraph.
From SnakeEyes.Iris Require Import RegisteredReply ImportExample ByteImportExample
  ByteImportRunner CacheExtension.
Require SnakeEyes.Iris.RegisteredCache SnakeEyes.Iris.ImportLedger.

Lemma cache_ready : RegisteredCache.supported ops pool.
Proof.
  destruct cache_live as (Hm & Hq & Hs & Hf & Ht & Hw).
  split; first exact Hm. split; last by repeat apply conj.
  intros b a s. exact (Hq b (a.1,normalize a.2) s).
Qed.

Lemma hooks_ready : ImportLedger.supported rescue_hooks pool.
Proof.
  split; first exact cache_ready. split; first exact audited.
  intros key s. apply check_live_exact. by vm_compute.
Qed.

Lemma decoded_ready : ready pool Some decode_again.
Proof.
  intros bytes s. unfold decode_again.
  have Hl := decoder_ready LastOwner bytes s.
  destruct (decode LastOwner bytes s) as [[x|e] t]; last exact Hl.
  apply check_live_exact. rewrite /alias. destruct (slot t); by vm_compute.
Qed.

Lemma supported_before : supported source pool.
Proof. exact (conj hooks_ready (conj decoded_ready ImportRescue.valid)). Qed.
Lemma supported_after : supported source (weak_heap linked).
Proof. exact (decoder_more _ _ live_more _ supported_before). Qed.

Lemma key_decoded : decode_again encoded begin = (Returned name,begin).
Proof. by vm_compute. Qed.
Lemma key_loaded : run_obtain rescue_hooks name begin = (Returned transient,ByteLifetime.loaded).
Proof. by vm_compute. Qed.
