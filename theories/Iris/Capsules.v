From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Capsules.
From SnakeEyes.Iris Require Import Contract.

Section Capsules.
  Context {Σ : gFunctors} {W O P E Handle V B : Type}.
  Variable model : capsule_model W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable argument : Handle -> option O -> iProp Σ.
  Variable expected : B -> option text -> iProp Σ.
  Variable denotes : V -> option P -> Prop.
  Variable storage : capsule P -> iProp Σ.
  Local Notation result := (api_result (option P) E).

  Definition deposit candidate :=
    match candidate with Some c => storage c | None => emp%I end.

  (* Successful construction transfers the lifetime obligations for the
     name, payload and destructor. On failure the caller gets them back. *)
  Definition create_spec (api : binding Σ (V * V * V) (api_result O E)) :=
    (□ ∀ p q r ptr name d w,
       ⌜denotes p ptr⌝ -∗ ⌜denotes q (fst <$> name)⌝ -∗ ⌜denotes r d⌝ -∗
       deposit (initial ptr name d) -∗ runtime w None -∗
       run api (p,q,r) (λ out, ∃ after,
         ⌜create model (initial ptr name d) w out after⌝ ∗
         (match out with Returned _ => emp | Raised _ => deposit (initial ptr name d) end) ∗
         runtime after (pending_error out)))%I.

  Definition valid_spec (api : binding Σ (Handle * B) bool) :=
    (□ ∀ h b obj name w err, argument h obj -∗ expected b name -∗ runtime w err -∗
       run api (h,b) (λ ok, ⌜ok = valid model w obj name⌝ ∗
         argument h obj ∗ expected b name ∗ runtime w err))%I.

  Definition pointer_spec (api : binding Σ (Handle * B) result) :=
    unary_spec runtime (λ a v, argument a.1 v.1 ∗ expected a.2 v.2)%I
      (λ v, read_pointer model v.1 v.2) api.

  Definition field_spec which (api : binding Σ Handle result) :=
    unary_spec runtime argument (read model which) api.

  (* This rule depends on the world being unchanged since validation.
     A matching name gives an address, with no permissions for its contents. *)
  Lemma run_valid_pointer api h b obj name w :
    valid model w obj name = true ->
    pointer_spec api -∗ argument h obj -∗ expected b name -∗ runtime w None -∗
    run api (h,b) (λ out, ⌜out = Returned (find model w obj name)⌝ ∗
      (argument h obj ∗ expected b name) ∗ runtime w None)%I.
  Proof.
    iIntros (Hvalid) "Hapi Harg Hname Hw".
    iApply (run_unary_known _ _ _ _ _ (obj,name) _ (Returned (find model w obj name)) w
      with "Hapi [Harg Hname] Hw"); last by iFrame.
    intros out after Hread. by eapply read_valid.
  Qed.

  (* Setters overwrite raw fields without disposing of their old values.
     The caller provides an exchange of resources for the new invariant.
     R captures what it regains, such as ownership of a displaced name.
     An invalid edit needs no exchange and returns R unchanged. *)
  Definition exchange w obj patch (R : iProp Σ) : iProp Σ :=
    match view model w obj with
    | None => R
    | Some c =>
        match replace c patch with
        | None => R
        | Some next => (storage c ==∗ storage next ∗ R)%I
        end
    end.

  Definition edit_spec which (api : binding Σ (Handle * V) (api_result unit E)) :=
    (□ ∀ h p obj patch w R, ⌜component_of patch = which⌝ -∗ ⌜denotes p (address_of patch)⌝ -∗
       argument h obj -∗ exchange w obj patch R -∗ runtime w None -∗
       run api (h,p) (λ out, argument h obj ∗ R ∗ ∃ after,
         ⌜update model obj patch w out after⌝ ∗ runtime after (pending_error out)))%I.

  (* Only a deallocator can invoke this protocol. A live receiver is
     insufficient. Field changes during the callback do not select a
     second destructor. *)
  Variable retiring : Handle -> O -> iProp Σ.
  Variable handlers : P -> binding Σ Handle unit.
  Variable free : binding Σ Handle unit.

  Definition destructor_spec :=
    (□ ∀ h x w c d err, ⌜contents model w x = Some c⌝ -∗ ⌜destructor c = Some d⌝ -∗
       retiring h x -∗ runtime w err -∗ run (handlers d) h (λ _,
         ∃ mid, ⌜invoke_destructor model d x err w mid⌝ ∗ retiring h x ∗ runtime mid err))%I.

  Definition retire_spec :=
    (□ ∀ h x w err, retiring h x -∗ runtime w err -∗ run free h (λ _,
      ∃ after, ⌜retire model x w after /\ contents model after x = None⌝ ∗ runtime after err))%I.

  Definition run_destroy h c (Φ : unit -> iProp Σ) :=
    match destructor c with
    | None => run free h Φ
    | Some d => run (handlers d) h (λ _, run free h Φ)
    end.

  Lemma destroy_correct h x c w err :
    contents model w x = Some c -> destructor_spec -∗ retire_spec -∗
    retiring h x -∗ runtime w err -∗
    run_destroy h c (λ _, ∃ after, ⌜destroy model x w err after⌝ ∗ runtime after err)%I.
  Proof.
    iIntros (Hc) "#Hdestruct #Hfree Hx Hw". rewrite /run_destroy.
    destruct (destructor c) as [d|] eqn:Hd.
    - iPoseProof ("Hdestruct" $! h x w c d err with "[] [] Hx Hw") as "Hcall"; try done.
      iApply (run_wand with "Hcall"). iIntros (_) "H".
      iDestruct "H" as (mid Hinvoke) "[Hx Hw]".
      iApply (run_wand with "(Hfree Hx Hw)"). iIntros (_) "H".
      iDestruct "H" as (after [Hr Hgone]) "Hw". iExists after. iFrame.
      iPureIntro. exists c, mid. rewrite Hd. done.
    - iApply (run_wand with "(Hfree Hx Hw)"). iIntros (_) "H".
      iDestruct "H" as (after [Hr Hgone]) "Hw". iExists after. iFrame.
      iPureIntro. exists c, w. rewrite Hd. done.
  Qed.
End Capsules.

Section Import.
  Context {Σ : gFunctors} {W O P E B : Type}.
  Variable model : import_model W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable bytes : B -> text -> iProp Σ.

  Definition import_spec (api : binding Σ B (api_result (option P) E)) :=
    unary_spec runtime bytes (import_call model) api.
End Import.
