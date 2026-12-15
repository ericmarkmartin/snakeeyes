From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects OnError Text Codecs Modules ImportCache
  RelativeNames ImportLevel.
From SnakeEyes.Iris Require Import Contract Effects.

Section Level.
  Context {Σ : gFunctors} {W O P E H V : Type}.
  Variable m : importer W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable optional : H -> option O -> iProp Σ.
  Variable number : V -> Z -> Prop.
  Let reg := registry (resolution m).
  Let ops := module_ops reg.

  Definition import_spec {S X} (arg : S -> X -> iProp Σ)
      (action : X -> option O -> option O -> option O -> Z -> effect W O E)
      (entry : binding Σ (S * H * H * H * V) (api_result O E)) : iProp Σ :=
    (□ ∀ p g l f v key globals locals fromlist level w, ⌜number v level⌝ -∗
      arg p key -∗ optional g globals -∗ optional l locals -∗ optional f fromlist -∗
      runtime w None -∗
      run_effect runtime entry (p,g,l,f,v) (action key globals locals fromlist level) w
        (λ _ _, arg p key ∗ optional g globals ∗ optional l locals ∗ optional f fromlist))%I.

  Definition object_spec := import_spec optional (import_object m).
  Definition bytes_spec {S} (bytes : S -> text -> iProp Σ) := import_spec bytes (import_bytes m).

  Definition direct_result key w (out : api_result O E) after :=
    match out with
    | Returned x => exists mid, obtain m key w (Returned x) mid /\
        release_all (release_value ops) [key; x] None mid after
    | Raised e => import_object m (Some key) None None None 0 w (Raised e) after
    end.

  (* The three null inputs can each be represented by the same handle.
     No package or fromlist callbacks can follow the import of an
     undotted name in this specialization. *)
  Lemma run_top entry p key s null zero w :
    payload (strings (codec_ops ops)) w key = Some s -> s <> [] -> first_part s = None ->
    number zero 0 ->
    object_spec entry -∗ optional p (Some key) -∗ □ optional null None -∗ runtime w None -∗
    run_effect runtime entry (p,null,null,null,zero) (direct_result key) w
      (λ _ _, optional p (Some key)).
  Proof.
    iIntros (Htext Hne Hplain Hzero) "#Hapi Hp #Hnull Hw".
    iPoseProof ("Hapi" $! p null null null zero (Some key) None None None 0 w
      with "[//] Hp Hnull Hnull Hnull Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hout) "[[Hp _] Hw]". iExists after. iFrame.
    iPureIntro. destruct out; [by eapply direct|done].
  Qed.
End Level.
