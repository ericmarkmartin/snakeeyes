From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text WideText.
From SnakeEyes.Iris Require Import Contract.
Local Open Scope Z_scope.

Section Transfer.
  Context {Σ : gFunctors} {W O E H L V S : Type}.
  Variable model : wide_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable optional : H -> option O -> iProp Σ.
  Variable count : V -> Z -> Prop.
  Variable flag : V -> bool -> Prop.
  Variable denotes : V -> option L -> Prop.
  Variable source : L -> Z -> option text -> iProp Σ.
  Variable target : representation -> L -> Z -> option S -> text -> iProp Σ.

  Definition from_spec (entry : binding Σ (L * V) (api_result O E)) :=
    unary_spec runtime
      (λ p arg, ⌜count p.2 arg.2 ∧ input_ok arg.1 arg.2⌝ ∗ source p.1 arg.2 arg.1)%I
      (λ arg, from_wide model arg.1 arg.2) entry.

  Definition wide_spec (entry : binding Σ (H * L * V) (api_result Z E)) : iProp Σ :=
    (□ ∀ h p v obj cap old w, ⌜count v cap ∧ wide_allowed (present old) cap⌝ -∗
       optional h obj -∗ target Wide p cap old [] -∗ runtime w None -∗
       run entry (h,p,v) (λ out, optional h obj ∗ ∃ written after,
         ⌜as_wide model obj (present old) cap w out written after⌝ ∗
         target Wide p cap old written ∗ runtime after (pending_error out)))%I.

  Definition ucs4_spec (entry : binding Σ (H * L * V * V) V) : iProp Σ :=
    (□ ∀ h p v f x s cap copy_null old w, ⌜count v cap ∧ flag f copy_null⌝ -∗
       ⌜string_view (strings model) w x s⌝ -∗ receiver h x -∗
       target UCS4 p cap old [] -∗ runtime w None -∗
       run entry (h,p,v,f) (λ r, receiver h x ∗ ∃ out written after,
         ⌜as_ucs4 model s (present old) cap copy_null w out written after⌝ ∗
         ⌜denotes r (match out with Returned _ => Some p | Raised _ => None end)⌝ ∗
         target UCS4 p cap old written ∗ runtime after (pending_error out)))%I.

  Lemma run_wide_query entry h p v x s cap w :
    count v cap -> payload (strings model) w x = Some s ->
    wide_spec entry -∗ optional h (Some x) -∗ target Wide p cap None [] -∗ runtime w None -∗
    run entry (h,p,v) (λ out, ⌜out = Returned (character_count s + 1)%Z⌝ ∗
      optional h (Some x) ∗ target Wide p cap None [] ∗ runtime w None)%I.
  Proof.
    iIntros (Hcap Hs) "#Hapi Hh Hp Hw".
    iPoseProof ("Hapi" $! h p v (Some x) cap None w with "[] Hh Hp Hw") as "Hcall".
    { iPureIntro. split; first done. by unfold wide_allowed. }
    iApply (run_wand with "Hcall"). iIntros (out) "[$ H]".
    iDestruct "H" as (written after Hact) "[Hp Hw]".
    rewrite /as_wide Hs in Hact. destruct Hact as [-> [-> ->]]. by iFrame.
  Qed.
End Transfer.

Section OwnedCopy.
  Context {Σ : gFunctors} {W O E H L V S : Type}.
  Variable model : wide_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable optional : H -> option O -> iProp Σ.
  Variable owned : representation -> V -> text -> iProp Σ.
  Variable absent : V -> Prop.
  Variable size : L -> option S -> iProp Σ.
  Variable returned_size : L -> option S -> api_result text E -> iProp Σ.

  Definition copy_result repr v (out : api_result text E) : iProp Σ :=
    match out with Returned data => owned repr v (terminated data) | Raised _ => ⌜absent v⌝%I end.

  Definition ucs4_copy_spec (entry : binding Σ H V) : iProp Σ :=
    (□ ∀ h x s w, ⌜string_view (strings model) w x s⌝ -∗ receiver h x -∗
       runtime w None -∗ run entry h (λ v, receiver h x ∗ ∃ out after,
         ⌜copy model UCS4 (Some x) true w out after⌝ ∗ copy_result UCS4 v out ∗
         runtime after (pending_error out)))%I.

  Definition wide_copy_spec (entry : binding Σ (H * L) V) : iProp Σ :=
    (□ ∀ h p old x w, optional h x -∗ size p old -∗ runtime w None -∗
       run entry (h,p) (λ v, optional h x ∗ ∃ out after,
         ⌜copy model Wide x (present old) w out after⌝ ∗ returned_size p old out ∗
         copy_result Wide v out ∗ runtime after (pending_error out)))%I.

  (* Only a consumer of an owned allocation is required here. The binding
     must account for both the storage and its deallocation permission. *)
  Definition release_spec (entry : binding Σ V unit) : iProp Σ :=
    (□ ∀ repr v data, owned repr v data -∗ run entry v (λ _, emp))%I.

  Lemma dispose_wide entry release h p old x w :
    wide_copy_spec entry -∗ release_spec release -∗
    optional h x -∗ size p old -∗ runtime w None -∗
    run entry (h,p) (λ v, optional h x ∗ ∃ out after,
      ⌜copy model Wide x (present old) w out after⌝ ∗ returned_size p old out ∗
      match out with
      | Returned _ => run release v (λ _, runtime after None)
      | Raised e => ⌜absent v⌝ ∗ runtime after (Some e)
      end)%I.
  Proof.
    iIntros "#Hapi #Hrelease Hh Hp Hw".
    iApply (run_wand with "(Hapi Hh Hp Hw)"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hcopy) "(Hp & Howned & Hw)".
    iExists out, after. iFrame "Hp". iSplit; first done.
    destruct out as [data|e]; last by iFrame.
    iApply (run_wand with "(Hrelease Howned)"). iIntros (_) "_". done.
  Qed.
End OwnedCopy.
