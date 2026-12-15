From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs Modules.
From SnakeEyes.Iris Require Import Contract.

Section Modules.
  Context {Σ : gFunctors} {W O P E H B V I : Type}.
  Variable model : module_model W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable bytes : B -> text -> iProp Σ.
  Local Notation result := (api_result O E).
  Local Notation status := (api_result unit E).

  Definition named_spec (api : binding Σ H result) :=
    unary_spec runtime receiver (new_named model) api.

  Definition new_spec (api : binding Σ B result) :=
    unary_spec runtime bytes (new_module model) api.

  Definition metadata_spec f (api : binding Σ H result) :=
    unary_spec runtime receiver (metadata model f) api.

  Lemma run_new_name api p x name w s :
    initialized model w x name ->
    string_view (Codecs.strings (codec_ops model)) w name s ->
    metadata_spec ModuleName api -∗ receiver p x -∗ runtime w None -∗
    run api p (λ out, ⌜out = Returned name⌝ ∗ receiver p x ∗ runtime w None)%I.
  Proof.
    iIntros (Hinit Hname) "Hapi Hp Hw".
    iApply (run_unary_known runtime receiver _ api p x w (Returned name) w with "Hapi Hp Hw").
    intros out after Hread. eapply read_initialized_name; eassumption.
  Qed.

  Variable borrow : W -> O -> V -> Prop.
  Definition dictionary_spec (api : binding Σ H V) :=
    (□ ∀ p x w m err, ⌜modules model w x = Some m⌝ -∗ receiver p x -∗ runtime w err -∗
       run api p (λ v, receiver p x ∗ ⌜borrow w (namespace_dict m) v⌝ ∗ runtime w err))%I.

  (* Both native pointers can legitimately be absent on a live module. *)
  Definition pointer_spec which (api : binding Σ H (option P)) :=
    (□ ∀ p x w m err, ⌜modules model w x = Some m⌝ -∗ receiver p x -∗ runtime w err -∗
       run api p (λ addr, receiver p x ∗ ⌜addr = module_ptr which m⌝ ∗ runtime w err))%I.

  (* A loan includes the right to recover the runtime state. It does
     not permit re-entry with a potentially invalidated pointer. *)
  Variable loan : W -> text -> V -> iProp Σ.
  Variable absent : V -> Prop.

  Definition metadata_bytes_spec f (api : binding Σ H V) :=
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗ run api p (λ v,
       receiver p x ∗ ∃ out after, ⌜metadata_bytes model f x w out after⌝ ∗
       match out with
       | Returned data => loan after data v
       | Raised e => ⌜absent v⌝ ∗ runtime after (Some e)
       end))%I.

  Definition doc_spec (api : binding Σ (H * B) status) :=
    unary_spec runtime (λ p a, receiver p.1 a.1 ∗ bytes p.2 a.2)%I
      (λ a, document model a.1 a.2) api.

  Definition type_spec (api : binding Σ (H * H) status) :=
    (□ ∀ p q x t w, ⌜type_input model w t⌝ -∗ receiver p x -∗ receiver q t -∗
       runtime w None -∗ run api (p, q) (λ out, receiver p x ∗ receiver q t ∗
         ∃ after, ⌜add_type model x t w out after⌝ ∗ runtime after (pending_error out)))%I.

  Variable integer : I -> Z -> iProp Σ.

  Definition int_spec (api : binding Σ (H * B * I) status) :=
    unary_spec runtime (λ p a, receiver p.1.1 a.1.1 ∗ bytes p.1.2 a.1.2 ∗ integer p.2 a.2)%I
      (λ a, add_integer model a.2 a.1.1 a.1.2) api.

  Definition string_spec (api : binding Σ (H * B * B) status) :=
    unary_spec runtime (λ p a, receiver p.1.1 a.1.1 ∗ bytes p.1.2 a.1.2 ∗ bytes p.2 a.2)%I
      (λ a, add_string model a.2 a.1.1 a.1.2) api.

  Variable borrowed_arg owned_arg : H -> option O -> iProp Σ.

  Definition add_input mode p value :=
    match mode with Keep => borrowed_arg p value | _ => owned_arg p value end.

  Definition remainder mode p value out :=
    if consumes (E := E) mode out then emp%I else add_input mode p value.

  Definition add_spec mode (api : binding Σ (H * B * H) status) :=
    (□ ∀ p k q x key value w err, ⌜value = None \/ err = None⌝ -∗
       receiver p x -∗ bytes k key -∗ add_input mode q value -∗ runtime w err -∗
       run api (p, k, q) (λ out, receiver p x ∗ bytes k key ∗ remainder mode q value out ∗
         ∃ after, ⌜add model mode x key value w err out after⌝ ∗ runtime after (pending_error out)))%I.

  Lemma run_add_null mode api p k q x key w m e :
    modules model w x = Some m -> add_spec mode api -∗ receiver p x -∗ bytes k key -∗
    add_input mode q None -∗ runtime w (Some e) -∗
    run api (p, k, q) (λ out, ⌜out = Raised e⌝ ∗ receiver p x ∗ bytes k key ∗
      remainder mode q None out ∗ runtime w (Some e))%I.
  Proof.
    iIntros (Hm) "#Hapi Hp Hk Hq Hw".
    iPoseProof ("Hapi" $! p k q x key None w (Some e) with "[] Hp Hk Hq Hw") as "Hcall".
    { iPureIntro. by left. }
    iApply (run_wand with "Hcall"). iIntros (out) "($ & $ & $ & H)".
    iDestruct "H" as (after Hout) "Hw".
    destruct (add_null _ _ _ _ _ _ _ _ _ Hm Hout) as [-> ->]. by iFrame.
  Qed.
End Modules.
