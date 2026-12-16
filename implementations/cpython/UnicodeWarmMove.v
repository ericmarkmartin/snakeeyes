From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CPython Require Import GCReference UnicodeClass UnicodeRecord UnicodeJoinProbe
  UnicodeJoinText UnicodeAppendProbe UnicodeMoveFrame UnicodeMoveGuard UnicodeMove
  UnicodeMoveMemory UnicodeMovePack UnicodeMovePrivate UnicodeWarmFields UnicodeWarmRead
  UnicodeWarmFlush.

Local Open Scope Z_scope.

Section Move.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Φ : val -> iProp Σ).

  (* Overflow keeps the cache as well as the object. Once past
     this guard the cache has been invalidated, and even a failed
     allocator returns the ordinary record with an empty cache. *)
  Definition uw_outcome e p new c s k bytes (n : nat) Φ :=
    (if bool_decide (Z.of_nat n > allocation_limit c) then
      tracer_disabled (um_runtime e) -∗ uw_text token new p c s k bytes -∗
        um_nomemory e (Φ (val_of_loc NULL_loc))
     else um_outcome token e p new c s n Φ)%I.

  Lemma uw_move e helper links p new c s k bytes n Φ :
    um_services token e helper links c -∗ uw_flush token e -∗
    tracer_disabled (um_runtime e) -∗ uw_text token new p c s k bytes -∗
    uw_outcome e p new c s k bytes n Φ -∗ um_mutate e p (Z.of_nat n) Φ.
  Proof.
    iIntros "(Hinit & #Hstore & #Hcache & Halloc) Hfree Htrace
      ([%Ha %Hfit] & Hticket & Hrecord & Hdata) Hnext".
    iPoseProof "Hstore" as "[#Hkind [#Hentry _]]".
    iPoseProof "Hcache" as "[[_ [#Hascii _]] _]".
    iPoseProof (uw_state token p c (character_count s) k bytes) as "#Hstate".
    iExists c, (uw_record token p c (character_count s) k bytes).
    iFrame "Hrecord". iSplitR.
    { iSplit.
      - iApply (uj_width_from with "Hstate Hkind"). by destruct c.
      - iApply (ua_ascii_from with "Hstate Hascii"). by destruct c. }
    iIntros "Hrecord". rewrite /um_attempt /uw_outcome. case_bool_decide as Hlarge.
    - by iApply ("Hnext" with "Htrace [$Hticket $Hrecord $Hdata]").
    - iApply (uw_purge _ _ _ _ _ _ _ _ _ Ha with "Hcache Hentry Hfree Hrecord Hdata").
      iIntros "Hrecord Hdata". iExists None. iFrame "Htrace". iIntros "Htrace".
      iApply (um_request_from_memory with "Halloc Hinit Hstore Htrace [-Hnext] Hnext").
      iApply um_pack. by iApply (uw_cold with "Hticket Hrecord Hdata").
  Qed.
End Move.
