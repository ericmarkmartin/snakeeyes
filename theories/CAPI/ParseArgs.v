From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed ParseArgs.
From SnakeEyes.Iris Require Import Contract ParseArgs.
From SnakeEyes.CAPI Require Import Reference Ternary Binding CString Stack AsciiConversion.
Require SnakeEyes.CAPI.VaList.

Definition input := (loc * Qp)%type.
Definition supplied (_ : unit) (ps : list loc) := ps.
Definition cursor_pointer (p : loc) (_ : list loc) := [p].

Definition parse_call {A} (args : A -> list loc -> list loc) (api : loc)
    (values : loc * input * A * list loc) :=
  let '(h,f,a,ps) := values in
  Call (Val api) (Val <$> (val_of_loc <$> (h :: f.1 :: args a ps))).

Definition unpack_call (api : loc) (values : loc * input * val * val * list loc) :=
  let '(h,f,lo,hi,ps) := values in
  Call (Val api) (Val <$> (val_of_loc h :: val_of_loc f.1 :: lo :: hi :: (val_of_loc <$> ps))).

Definition count (v : val) n := val_to_Z v ssize_t = Some (Z.of_nat n).

(* Preserve uninitialized pointer-sized storage without interpreting its
   contents. The parser only overwrites outputs it reaches. *)
Fixpoint apply_writes {O} (address : O -> loc) (old : list val) (changes : list (option O)) :=
  match changes, old with
  | Some x :: rest, _ :: tail => val_of_loc (address x) :: apply_writes address tail rest
  | None :: rest, v :: tail => v :: apply_writes address tail rest
  | _, _ => old
  end.

Lemma write_position {O} address previous changes i (x : O) :
  length changes <= length previous -> changes !! i = Some (Some x) ->
  apply_writes address previous changes !! i = Some (val_of_loc (address x)).
Proof.
  revert previous i. induction changes as [|[y|] rest IH]; intros [|v vs] [|i] Hlen H;
    simpl in *; try done; try lia.
  all: first [by injection H as -> | apply IH; [lia|done]].
Qed.

Lemma unwritten_position {O} address previous (changes : list (option O)) i :
  (changes !! i = None ∨ changes !! i = Some None) ->
  apply_writes address previous changes !! i = previous !! i.
Proof.
  revert previous i. induction changes as [|[y|] rest IH]; intros [|v vs] [|i] H;
    simpl in *; try done; try by apply IH.
  by destruct H.
Qed.

Section Slots.
  Context `{!refinedcG Σ}.
  Definition cell (p : loc) (v : val) :=
    (⌜has_layout_loc p void* ∧ has_layout_val v void*⌝ ∗ p ↦ v)%I.
  Definition cells ps vs := ([∗ list] p; v ∈ ps; vs, cell p v)%I.

  Lemma output_space p : p ↦|void*| -∗ ∃ v, cells [p] [v].
  Proof.
    iIntros "Hp". iDestruct "Hp" as (v Hv Hp) "Hp". iExists v. rewrite /cells /cell /=. by iFrame.
  Qed.

  Definition direct (_ : unit) (_ : list loc) : iProp Σ := emp%I.
  Definition va_cursor (project : VaList.projection Σ) a ps :=
    VaList.active project a (VaList.Ptr VaList.ObjectOut <$> ps).

  Context {W O E : Type}.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Definition storage : output_ops Σ W O loc val :=
    OutputOps cells (λ w, apply_writes (address w)) (λ w x, live w x ∧ (address w x).2 ≠ 0).

  Definition parse_entry {A} (call : A -> expr) : binding Σ A (report O E) :=
    caesium_binding call (λ v out,
      val_to_Z v i32 = Some (encode_result (λ _, 1%Z) 0%Z (status out)).1).

  Variable m : parser W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Definition parse_api how n api :=
    parse_spec m runtime storage (live_argument receiver) name direct how n
      (parse_entry (parse_call supplied api)).
  Definition list_api project n api :=
    parse_spec m runtime storage (live_argument receiver) name (va_cursor project) TupleInput n
      (parse_entry (parse_call cursor_pointer api)).
  Definition unpack_api n api :=
    unpack_spec m runtime storage (live_argument receiver) optional_cstring_fraction count n
      (parse_entry (unpack_call api)).

  Definition held h f bytes t w v :=
    (live_argument receiver h (Some t) ∗ name f bytes ∗
      ∃ out after, ⌜parse m TupleInput (Pattern 1 0 0) (Some t) w out after⌝ ∗
        match status out with
        | Raised e => ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime after (Some e)
        | Returned _ => ∃ x, ⌜contents (arrays m) TuplePayload w t = Some [x] ∧
            after = w ∧ val_to_loc v = Some (address w x)⌝ ∗
            optional_ref owned (Some x) v ∗ runtime after None
        end)%I.

  Lemma wp_hold_calls api promote h f bytes t w dest :
    matches (Pattern 1 0 0) bytes ->
    parse_api TupleInput 1 api -∗ xnewref_spec runtime owned live address promote -∗
    live_argument receiver h (Some t) -∗ name f bytes -∗ dest ↦|void*| -∗ runtime w None -∗
    WP call_three api h (val_of_loc f.1) dest {{ v,
      (⌜val_to_Z v i32 = Some 0⌝ ∗ dest ↦|void*| ∗ held h f bytes t w (val_of_loc NULL_loc)) ∨
      (⌜val_to_Z v i32 = Some 1⌝ ∗ ∃ ptr, ⌜has_layout_loc dest void*⌝ ∗
        dest ↦ val_of_loc ptr ∗ WP Call (Val promote) [Val ptr] {{ held h f bytes t w }}) }}.
  Proof.
    iIntros (Hmatch) "#Hapi #Hkeep Ht Hfmt Hd Hw".
    iDestruct (output_space with "Hd") as (old) "Hd".
    iPoseProof ("Hapi" $! h f tt [dest] [old] (Pattern 1 0 0) bytes (Some t) w
      with "[] Ht Hfmt [] Hd Hw") as "H"; last first.
    - iApply (wp_wand with "H"). iIntros (v) "H".
      iDestruct "H" as (out Hv) "(Ht & Hfmt & _ & H)".
      iDestruct "H" as (after Hparse) "[(_ & Hdest & %Hlive) Hw]".
      destruct (status out) as [[]|e] eqn:Hstatus; rewrite ?Hstatus in Hv, Hlive.
      + destruct (unpack_success m 1 1 t w out after Hparse Hstatus) as
          (xs & Htuple & Hlen & -> & ->).
        destruct xs as [|x [|y xs]]; simpl in Hlen; try lia.
        simpl in Hlive. inversion Hlive as [|? ? [Hx Hnz] _]; subst.
        iDestruct "Hdest" as "[[%Hdest Hd] _]". destruct Hdest as [Ha _].
        iRight. iSplit; first done. iExists (address w x). iFrame "Hd". iSplit; first done.
        iPoseProof ("Hkeep" $! (val_of_loc (address w x)) (Some x) w None with "[] Hw") as "H".
        { iPureIntro. split; first done. split; [apply val_to_of_loc|done]. }
        iApply (wp_wand with "H"). iIntros (r) "(%Hr & Href & Hw)".
        rewrite val_to_of_loc in Hr. iFrame "Ht Hfmt". iExists (accepted [x]), w.
        iSplit; first done. iExists x. by iFrame.
      + have Hnone := proj1 (positional_failure _ _ _ _ _ _ _ _ Hparse Hstatus).
        rewrite Hnone. iDestruct "Hdest" as "[[%Hdest Hd] _]". destruct Hdest as [Ha Hold].
        iLeft. iSplit; first done. iSplitL "Hd"; first by iExists old; iFrame.
        iFrame "Ht Hfmt". iExists out, after. iSplit; first done. rewrite Hstatus.
        iFrame "Hw". iPureIntro. apply val_to_of_loc.
    - done.
    - iPureIntro. rewrite /valid /=. repeat split; try done. change (1 <= 8)%nat. lia.
  Qed.
End Slots.
