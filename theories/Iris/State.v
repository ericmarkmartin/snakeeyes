From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Exception Errors State ExceptionStack.
From SnakeEyes.Iris Require Import Contract.

Section Handled.
  Context {Σ : gFunctors} {W O E H V : Type}.
  Variable model : state_model W O E.
  Let view := exceptions (errors model).
  Variable runtime : W -> option E -> iProp Σ.
  Variable argument : H -> option O -> iProp Σ.
  Variable reference : option O -> V -> iProp Σ.

  Definition get_handled_spec (entry : binding Σ unit V) : iProp Σ :=
    (□ ∀ w err, runtime w err -∗ run entry tt (λ v,
      reference (instance view <$> handled view w) v ∗ runtime w err))%I.

  Definition set_handled_spec (entry : binding Σ H unit) : iProp Σ :=
    (□ ∀ p obj next w err, ⌜handler_input view w obj next⌝ -∗
      argument p obj -∗ runtime w err -∗ run entry p (λ _, argument p obj ∗
        ∃ after, ⌜change_handler model next w err after⌝ ∗ runtime after err))%I.

  (* Releasing the previous handler can run a finalizer. The next
     getter observes the handler stack after that release. *)
  Definition change_post p obj next w err v : iProp Σ :=
    (argument p obj ∗ ∃ after, ⌜change_handler model next w err after⌝ ∗
      reference (instance view <$> handled view after) v ∗ runtime after err)%I.

  Lemma run_change_handled set get p obj next w err :
    handler_input view w obj next ->
    set_handled_spec set -∗ get_handled_spec get -∗ argument p obj -∗ runtime w err -∗
    run set p (λ _, run get tt (change_post p obj next w err)).
  Proof.
    iIntros (Hnext) "#Hset #Hget Hp Hw".
    iApply (run_wand with "(Hset [//] Hp Hw)"). iIntros (_) "[Hp H]".
    iDestruct "H" as (after Hstep) "Hw".
    iApply (run_wand with "(Hget Hw)"). iIntros (v) "[Href Hw]".
    iFrame "Hp". iExists after. by iFrame.
  Qed.

  (* Clearing an empty local slot leaves no old reference to drop.
     The getter can still return a new reference to an outer handler. *)
  Lemma inherited_handler frames s p obj w err v :
    reflects_handlers model frames -> frames w = push_frame None s ->
    change_post p obj None w err v -∗
    argument p obj ∗ reference (instance view <$> visible_handler s) v ∗
      ∃ after, ⌜change_handler model None w err after⌝ ∗ runtime after err.
  Proof.
    iIntros (Hlaws Hframe) "[$ H]". iDestruct "H" as (after Hchange) "[Href Hw]".
    destruct (clear_local model frames Hlaws w err after s None Hframe Hchange)
      as [mid [Hvisible Hrelease]]. simpl in Hrelease. subst after.
    rewrite -Hvisible. iFrame "Href". iExists mid. by iFrame.
  Qed.
End Handled.

Section Triples.
  Context {Σ : gFunctors} {W O E V : Type}.
  Variable model : state_model W O E.
  Let view := exceptions (errors model).
  Variable runtime : W -> option E -> iProp Σ.
  Variable reference : option O -> V -> iProp Σ.
  Local Notation values := (V * V * V)%type.

  (* Each field transfers its own reference, including aliases. A
     missing field and a reference to the None singleton are distinct.
     Storage for in-out triples belongs to the language binding. *)
  Definition triple_refs parts (v : values) : iProp Σ :=
    (reference (exc_type parts) v.1.1 ∗ reference (exc_value parts) v.1.2 ∗
     reference (exc_trace parts) v.2)%I.

  Definition fetch_spec (snapshot : W -> option E -> triple O)
      (resume : option E -> option E) (entry : binding Σ unit values) : iProp Σ :=
    (□ ∀ w err, runtime w err -∗ run entry tt (λ v,
      triple_refs (snapshot w err) v ∗ runtime w (resume err)))%I.

  Definition fetch_pending_spec := fetch_spec (pending_parts view) (λ _, None).
  Definition get_info_spec := fetch_spec (λ w _, handled_parts view w) id.

  Definition restore_spec (entry : binding Σ values unit) : iProp Σ :=
    (□ ∀ v w old saved, triple_refs (pending_parts view w saved) v -∗ runtime w old -∗
      run entry v (λ _, ∃ after, ⌜clear_effect (release_pending model saved) old w after⌝ ∗
        runtime after saved))%I.

  Definition set_info_spec (entry : binding Σ values unit) : iProp Σ :=
    (□ ∀ v parts next w err, ⌜handler_input view w (exc_value parts) next⌝ -∗
      triple_refs parts v -∗ runtime w err -∗ run entry v (λ _,
        ∃ after, ⌜set_info model parts next w err after⌝ ∗ runtime after err))%I.

  Definition normalize_spec (entry : binding Σ values values) : iProp Σ :=
    (□ ∀ v parts w, ⌜valid_input model w parts⌝ -∗ triple_refs parts v -∗ runtime w None -∗
      run entry v (λ u, ∃ result after, ⌜normalize_parts model parts w result after⌝ ∗
        triple_refs result u ∗ runtime after None))%I.

  Lemma run_roundtrip fetch restore w err :
    fetch_pending_spec fetch -∗ restore_spec restore -∗ runtime w err -∗
    run fetch tt (λ v, run restore v (λ _, runtime w err)).
  Proof.
    iIntros "#Hfetch #Hrestore Hw".
    iApply (run_wand with "(Hfetch Hw)"). iIntros (v) "[Hrefs Hw]".
    iPoseProof ("Hrestore" $! v w None err with "Hrefs Hw") as "H".
    iApply (run_wand with "H"). iIntros (_) "H". iDestruct "H" as (after Hclear) "Hw".
    by simpl in Hclear; subst after.
  Qed.

  Lemma run_normalize_empty normalize v w :
    normalize_spec normalize -∗ triple_refs empty_triple v -∗ runtime w None -∗
    run normalize v (λ u, triple_refs empty_triple u ∗ runtime w None)%I.
  Proof.
    iIntros "#Hnorm Hrefs Hw".
    iPoseProof ("Hnorm" $! v empty_triple w with "[] Hrefs Hw") as "H"; first done.
    iApply (run_wand with "H"). iIntros (u) "H".
    iDestruct "H" as (result after Hnorm) "[Hrefs Hw]".
    destruct (normalize_empty model w result after Hnorm) as [-> ->]. by iFrame.
  Qed.
End Triples.
