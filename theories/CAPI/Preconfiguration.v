From iris.algebra Require Import auth frac gmap.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Metadata Preconfiguration.
From SnakeEyes.Iris Require Import Contract Metadata Preconfiguration.
From SnakeEyes.CAPI Require Import Unary Binding Metadata.
Require SnakeEyes.CAPI.SysArgv.

(* Byte ranges are disjoint even if an attempted alias has different
   provenance or begins part-way through one wide character. *)
Definition disjoint (p : loc) (n : nat) (r : loc) (k : nat) :=
  ∀ (i j : nat), (i < n)%nat -> (j < k)%nat -> p.2 + i ≠ r.2 + j.

Section Storage.
  Context `{!refinedcG Σ}.

  Lemma separate_ranges p (data : val) r q (more : val) :
    p ↦ data -∗ r ↦{q} more -∗ ⌜disjoint p (length data) r (length more)⌝.
  Proof.
    rewrite heap_mapsto_eq /heap_mapsto_def. iIntros "[_ Hp] [_ Hr]".
    rewrite /disjoint. iIntros (i j Hi Hj).
    destruct (lookup_lt_is_Some_2 data i Hi) as [a Ha].
    destruct (lookup_lt_is_Some_2 more j Hj) as [b Hb].
    iDestruct (big_sepL_lookup _ _ i a Ha with "Hp") as "Hp".
    iDestruct (big_sepL_lookup _ _ j b Hb with "Hr") as "Hr".
    rewrite heap_mapsto_mbyte_eq.
    iDestruct "Hp" as (id _) "Hp". iDestruct "Hr" as (id' _) "Hr".
    iDestruct (own_valid_2 with "Hp Hr") as %Hvalid. iPureIntro.
    intros Heq. change ((p +ₗ i).2 = (r +ₗ j).2) in Heq.
    rewrite -auth_frag_op auth_frag_valid Heq singleton_op singleton_valid in Hvalid.
    destruct Hvalid as [[Hfrac _] _].
    apply (Qp.not_add_le_l 1 q). exact Hfrac.
  Qed.

  Definition source (p : loc * Qp) (input : option text) : iProp Σ :=
    match input with
    | None => ⌜p.1 = NULL_loc⌝%I
    | Some data => SysArgv.wide_string p.1 p.2 data
    end.

  Variable frame : paths -> loc -> loc -> iProp Σ.

  (* The frame covers the pointer fields, raw deallocation rights and
     any other configuration state. Both old strings are owned fully.
     This excludes using a pointer into a released field as its own
     replacement and lets a setter keep the caller's fraction intact. *)
  Definition protected (settings : paths) : iProp Σ :=
    (∃ program home, frame settings program home ∗
      source (program,1%Qp) (program_name settings) ∗
      source (home,1%Qp) (python_home settings))%I.

  Definition separate (oldp : loc) (old : option text) (p : loc) (input : option text) :=
    match old, input with
    | Some a, Some b => disjoint oldp (length (words a)) p (length (words b))
    | _, _ => True
    end.

  Lemma separate_source oldp old p input :
    source (oldp,1%Qp) old -∗ source p input -∗ ⌜separate oldp old p.1 input⌝.
  Proof.
    destruct old as [a|], input as [b|]; simpl; try by iIntros.
    iIntros "[_ Ha] [_ Hb]". by iApply (separate_ranges with "Ha Hb").
  Qed.

  Lemma input_independent settings p input :
    protected settings -∗ source p input -∗
    ∃ program home, frame settings program home ∗
      source (program,1%Qp) (program_name settings) ∗
      source (home,1%Qp) (python_home settings) ∗ source p input ∗
      ⌜separate program (program_name settings) p.1 input⌝ ∗
      ⌜separate home (python_home settings) p.1 input⌝.
  Proof.
    iIntros "H Hinput". iDestruct "H" as (program home) "(Hframe & Hprog & Hhome)".
    iExists program, home. iFrame "Hframe".
    iAssert (⌜separate program (program_name settings) p.1 input⌝)%I as %Hprog.
    { by iApply (separate_source with "Hprog Hinput"). }
    iAssert (⌜separate home (python_home settings) p.1 input⌝)%I as %Hhome.
    { by iApply (separate_source with "Hhome Hinput"). }
    by iFrame.
  Qed.
End Storage.


Section Preconfiguration.
  Context `{!refinedcG Σ}.
  Variable permission : iProp Σ.
  Variable frame : paths -> loc -> loc -> iProp Σ.
  Variable duplicate : selection -> paths -> text -> iProp Σ.
  Let configured := protected frame.
  Let reserve := space duplicate.

  Definition put_entry api : binding Σ (loc * Qp) unit :=
    projected_binding (λ p : loc * Qp, call_ptr api p.1) (λ _, tt).

  Definition set_api which api :=
    set_spec permission configured source duplicate which (put_entry api).

  Definition copy_post which p input settings v : iProp Σ :=
    (∃ r, ⌜val_to_loc v = Some r⌝ ∗
      readback permission configured source NULL_loc wide which p input settings r)%I.

  Lemma wp_readback which put get p input settings :
    set_api which put -∗ path_api configured (key which) get -∗
    permission -∗ configured settings -∗ source p input -∗ reserve which input settings -∗
    WP call_ptr put p.1 {{ _, WP Call (Val get) []
      {{ copy_post which p input settings }} }}.
  Proof.
    apply (run_readback permission configured source duplicate NULL_loc wide
      which (put_entry put) (entry get) p input settings).
  Qed.

  (* The borrowed result itself can be returned to the configuration
     before startup. Owning all of the input also proves a distinct
     backing allocation for the copied words. *)
  Lemma copied_storage which p data settings v :
    data <> [] ->
    copy_post which (p,1%Qp) (Some data) settings v -∗
    (∃ r, ⌜val_to_loc v = Some r ∧ disjoint p (length (words data)) r (length (words data))⌝) ∗
    permission ∗ configured (set which (Some data) settings) ∗ source (p,1%Qp) (Some data).
  Proof.
    iIntros (Hnonempty) "H". iDestruct "H" as (r Hv) "H".
    iSplit.
    - iDestruct "H" as "(_ & [_ Hp] & H)".
      have Hstore : stored (Some data) = Some data by destruct data.
      rewrite /path_result set_field Hstore.
      iDestruct "H" as "[_ H]". iDestruct "H" as (q) "[[_ Hr] _]".
      iExists r. iDestruct (separate_ranges with "Hp Hr") as %Hsep. done.
    - by iApply (close_readback with "H").
  Qed.

  Definition pair_result second p q first_input second_input settings v : iProp Σ :=
    (∃ r, ⌜val_to_loc v = Some r⌝ ∗
      pair_post permission configured source NULL_loc wide second p q
        first_input second_input settings r)%I.

  Lemma wp_pair_calls second put next get p q first_input second_input settings :
    set_api SetProgram put -∗ set_api second next -∗ path_api configured ProgramName get -∗
    permission -∗ configured settings -∗ source p first_input -∗ source q second_input -∗
    reserve SetProgram first_input settings -∗
    reserve second second_input (set SetProgram first_input settings) -∗
    WP call_ptr put p.1 {{ _, WP call_ptr next q.1 {{ _, WP Call (Val get) []
      {{ pair_result second p q first_input second_input settings }} }} }}.
  Proof.
    apply (run_pair permission configured source duplicate NULL_loc wide second
      (put_entry put) (put_entry next) (entry get) p q first_input second_input settings).
  Qed.
End Preconfiguration.
