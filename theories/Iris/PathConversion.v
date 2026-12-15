From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text PathConversion.
From SnakeEyes.Iris Require Import Contract.

Inductive response := Converted | Failed | Cleaned.
Definition reply {O E} (out : api_result O E) :=
  match out with Returned _ => Converted | Raised _ => Failed end.

Section Paths.
  Context {Σ : gFunctors} {W O E H L S : Type}.
  Variable model : path_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable absent : H.
  Variable saved : L -> S -> iProp Σ.
  Variable strong : L -> O -> iProp Σ.
  Variable cleared : L -> iProp Σ.
  Local Notation entry := (binding Σ (H * L) response).
  Local Notation result := (api_result O E).

  Definition path_spec (api : binding Σ H result) :=
    unary_spec runtime receiver (resolve model) api.

  Definition output p old (out : result) :=
    match out with Returned x => strong p x | Raised _ => saved p old end.

  Definition convert_spec kind (api : entry) : iProp Σ :=
    (□ ∀ h p old x w, receiver h x -∗ saved p old -∗ runtime w None -∗
       run api (h,p) (λ code, receiver h x ∗ ∃ out after,
         ⌜code = reply out ∧ convert model kind x w out after⌝ ∗
         output p old out ∗ runtime after (pending_error out)))%I.

  (* The same converter acts as a cleanup function when its first
     argument is absent. It consumes the previously returned reference. *)
  Definition cleanup_spec (api : entry) : iProp Σ :=
    (□ ∀ p obj w err, strong p obj -∗ runtime w err -∗
       run api (absent,p) (λ code, ⌜code = Cleaned⌝ ∗ cleared p ∗
         ∃ after, ⌜release model obj err w after⌝ ∗ runtime after err))%I.

  Definition converter_spec kind api :=
    (convert_spec kind api ∧ cleanup_spec api)%I.

  Lemma run_pass_through kind api h p old x data w :
    view model w x = Some (kind,data) -> ~ In 0%Z data ->
    convert_spec kind api -∗ receiver h x -∗ saved p old -∗ runtime w None -∗
    run api (h,p) (λ code, ⌜code = Converted⌝ ∗ receiver h x ∗ strong p x ∗ runtime w None)%I.
  Proof.
    iIntros (Hx Hnul) "#Hapi Hh Hp Hw".
    iApply (run_wand with "(Hapi Hh Hp Hw)"). iIntros (code) "[$ H]".
    iDestruct "H" as (out after [-> Hconvert]) "[Hp Hw]".
    destruct (pass_through _ _ _ _ _ _ _ Hx Hnul Hconvert) as [-> ->]. by iFrame.
  Qed.

  Lemma run_convert_cleanup kind api h p old x w :
    converter_spec kind api -∗ receiver h x -∗ saved p old -∗ runtime w None -∗
    run api (h,p) (λ code, receiver h x ∗ ∃ out after,
      ⌜code = reply out ∧ convert model kind x w out after⌝ ∗
      match out with
      | Raised e => saved p old ∗ runtime after (Some e)
      | Returned y => ⌜accepted model kind after y⌝ ∗
          run api (absent,p) (λ cleanup, ⌜cleanup = Cleaned⌝ ∗ cleared p ∗
            ∃ final, ⌜release model y None after final⌝ ∗ runtime final None)
      end)%I.
  Proof.
    iIntros "#Hapi Hh Hp Hw". iDestruct "Hapi" as "[#Hconvert #Hcleanup]".
    iApply (run_wand with "(Hconvert Hh Hp Hw)"). iIntros (code) "[$ H]".
    iDestruct "H" as (out after [Heq Hout]) "[Hp Hw]".
    iExists out, after. iSplit; first done. destruct out as [y|e]; last by iFrame.
    iSplit; first by iPureIntro; eapply converted; eassumption.
    iApply ("Hcleanup" with "Hp Hw").
  Qed.
End Paths.
