From Stdlib Require Import ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result Objects CacheProgram ImportSurface ByteImportRunner.
From SnakeEyes.Iris Require Import GraphTransition RegisteredReply RegisteredCache
  ImportLedger ByteImportRunner.

(* The reply interfaces require live identities. Adding an observer or
   changing a table's strong edges can preserve these obligations even
   when the object records themselves are different. *)
Section Extension.
  Context {S : Type} `{Countable Id}.
  Variable old new : object_heap Id.
  Hypothesis Hlive : ∀ x, live old x -> live new x.

  Lemma available_more x : available old x -> available new x.
  Proof. destruct x; [apply Hlive|done]. Qed.

  Lemma ready_more {A B} item (read : A -> S -> api_result B Id * S) :
    ready old item read -> ready new item read.
  Proof. intros Hr a s. by apply available_more, Hr. Qed.

  Lemma cache_more (p : program S Id) :
    RegisteredCache.supported p old -> RegisteredCache.supported p new.
  Proof.
    intros (Hm & Hq & Hspec & Hflag & Heval & Hcall).
    split; first by intros s; apply Hlive,Hm.
    split; first by intros b; apply ready_more,Hq.
    repeat apply conj; by apply ready_more.
  Qed.

  Lemma hooks_more (c : ImportSurface.callbacks S Id) :
    ImportLedger.supported c old -> ImportLedger.supported c new.
  Proof.
    intros (Hcache & Hnotify & Hload). split; first by apply cache_more.
    split; by apply ready_more.
  Qed.

  Lemma decoder_more (b : source S Id) :
    ByteImportRunner.supported b old -> ByteImportRunner.supported b new.
  Proof.
    intros (Hhooks & Hdecoder & Hlaw).
    split; first by apply hooks_more. split; [by apply ready_more|done].
  Qed.
End Extension.
