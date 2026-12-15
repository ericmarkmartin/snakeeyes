From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.

(* The actual list may mention a handle many times. The caller chooses
   which references justify access. It gets those very resources back
   without ever having to duplicate an exclusive permission. *)
Definition covers {A : Type} (loans actual : list A) :=
  forall a, a ∈ actual -> a ∈ loans.

Lemma covers_self {A : Type} (xs : list A) : covers xs xs.
Proof. by intros a Ha. Qed.

Lemma covers_twice {A : Type} (a : A) : covers [a] [a;a].
Proof. intros b. rewrite !elem_of_cons. tauto. Qed.

Definition borrowed_list {Σ : gFunctors} {Handle Id : Type}
    (receiver : Handle -> Id -> iProp Σ) (loans : list (Handle * Id)) :=
  ([∗ list] a ∈ loans, receiver a.1 a.2)%I.

Lemma borrowed_argument {Σ : gFunctors} {Handle Id : Type}
    (receiver : Handle -> Id -> iProp Σ) loans actual p x :
  covers loans actual -> (p,x) ∈ actual ->
  borrowed_list receiver loans -∗
    receiver p x ∗ (receiver p x -∗ borrowed_list receiver loans).
Proof.
  intros Hcover Hitem. destruct (list_elem_of_lookup_1 _ _ (Hcover _ Hitem)) as [i Hi].
  iIntros "H". iDestruct (big_sepL_lookup_acc _ _ i _ Hi with "H") as "[$ H]".
  done.
Qed.
