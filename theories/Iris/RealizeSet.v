From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Number SetInsertion.
From SnakeEyes.Iris Require Import Contract Realization TableLookup SetAdd SetRemoval.

(* Each composite operation inherits termination of the component
   resource updates. In particular every branch that drops a temporary
   must run that drop before it can witness the postcondition. *)
Section Composition.
  Context {Σ : gFunctors} {O E : Type} {maximum : Z}.
  Local Notation hash := (hash_value maximum).
  Local Notation args := (O * O * hash)%type.
  Local Notation status := (api_result unit E).
  Local Notation dest := (api_result (option set_slot) E).

  Lemma realize_commit (link : binding Σ (args * set_slot) (option Z))
      (grow : binding Σ (O * Z) status) (drop : binding Σ O unit) :
    realizable link -> realizable grow -> realizable drop ->
    realizable (commit_binding link grow drop).
  Proof.
    iIntros (Hlink Hgrow Hdrop [[[x key] h] [[slot|]|e]] Φ) "H".
    - iMod (Hlink (x,key,h,slot) _ with "H") as ([n|]) "H"; last by iExists (Returned tt).
      by iApply (Hgrow (x,n)).
    - iMod (Hdrop key _ with "H") as (_) "H". by iExists (Returned tt).
    - iMod (Hdrop key _ with "H") as (_) "H". by iExists (Raised e).
  Qed.

  Lemma realize_add (compute : binding Σ O (api_result hash E)) (take : binding Σ O unit)
      (find : binding Σ args dest) (install : binding Σ (args * dest) status) :
    realizable compute -> realizable take -> realizable find -> realizable install ->
    realizable (add_binding compute take find install).
  Proof.
    iIntros (Hcompute Htake Hfind Hinstall [x key] Φ) "H".
    iMod (Hcompute key _ with "H") as ([h|e]) "H"; last by iExists (Raised e).
    iMod (Htake key _ with "H") as (_) "H".
    iMod (Hfind (x,key,h) _ with "H") as (d) "H".
    by iApply (Hinstall (x,key,h,d)).
  Qed.

  Lemma realize_detach (remove : binding Σ (O * O) unit) (drop : binding Σ O unit) :
    realizable remove -> realizable drop -> realizable (detach_one remove drop).
  Proof.
    iIntros (Hremove Hdrop [x key] Φ) "H".
    iMod (Hremove (x,key) _ with "H") as (_) "H". by iApply (Hdrop key).
  Qed.

  Lemma realize_discard (read : binding Σ (O * O) (api_result (option O) E))
      (remove : binding Σ (O * O) unit) :
    realizable read -> realizable remove -> realizable (discard_binding read remove).
  Proof.
    iIntros (Hread Hremove [x key] Φ) "H".
    iMod (Hread (x,key) _ with "H") as ([[resident|]|e]) "H".
    - iMod (Hremove (x,resident) _ with "H") as (_) "H". by iExists (Returned true).
    - by iExists (Returned false).
    - by iExists (Raised e).
  Qed.

  Lemma realize_pop (peek : binding Σ O (option (Z * O))) (take : binding Σ (O * Z) unit)
      (raise : binding Σ unit E) :
    realizable peek -> realizable take -> realizable raise ->
    realizable (pop_binding peek take raise).
  Proof.
    iIntros (Hpeek Htake Hraise x Φ) "H". iMod (Hpeek x _ with "H") as ([[i key]|]) "H".
    - iMod (Htake (x,i) _ with "H") as (_) "H". by iExists (Returned key).
    - iMod (Hraise tt _ with "H") as (e) "H". by iExists (Raised e).
  Qed.
End Composition.
