From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects MethodDef CFunctions.
From SnakeEyes.Iris Require Import Contract Effects.

Inductive constructor := Basic | WithModule | WithClass.
Definition permitted {O : Type} kind (module cls : option O) :=
  match kind with
  | Basic => module = None ∧ cls = None
  | WithModule => cls = None
  | WithClass => True
  end.

Section Functions.
  Context {Σ : gFunctors} {W O Fn E H D : Type}.
  Variable m : function_model W O Fn E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable declaration : D -> method_def Fn -> iProp Σ.
  Variable input : H -> option O -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.

  Definition create_spec kind (entry : binding Σ (D * H * H * H) (api_result O E)) :=
    (□ ∀ dp p q r d self module cls w,
      ⌜permitted kind module cls ∧
        match cls with Some x => class_object m w x | None => True end⌝ -∗
      □ declaration dp d -∗ input p self -∗ input q module -∗ input r cls -∗ runtime w None -∗
      run_effect runtime entry (dp,p,q,r) (create m d self module cls) w
        (λ _ _, input p self ∗ input q module ∗ input r cls))%I.

  Lemma run_create kind entry dp p q r d self module cls w :
    permitted kind module cls ->
    (match cls with Some x => class_object m w x | None => True end) ->
    create_spec kind entry -∗ □ declaration dp d -∗ input p self -∗ input q module -∗
    input r cls -∗ runtime w None -∗
    run_effect runtime entry (dp,p,q,r) (create m d self module cls) w
      (λ out after, input p self ∗ input q module ∗ input r cls ∗
        ⌜match out with Returned f => inspect m after f = Some (Builtin d self module cls)
                       | Raised _ => True end⌝)%I.
  Proof.
    iIntros (Hkind Hcls) "#Hapi #Hd Hp Hq Hr Hw".
    iPoseProof ("Hapi" $! dp p q r d self module cls w with "[] Hd Hp Hq Hr Hw") as "H"; first done.
    iApply (run_effect_wand with "H"). iIntros (out after Hnew) "($ & $ & $)".
    iPureIntro. destruct out as [f|e]; last done. by eapply created.
  Qed.

  Context {T V : Type}.
  Variable project : builtin O Fn -> T.
  Variable represents : W -> api_result T E -> V -> Prop.

  Definition get_spec (entry : binding Σ H V) :=
    (□ ∀ h f w, receiver h f -∗ runtime w None -∗
      run entry h (λ v, ∃ out after, ⌜get m project f w out after ∧ represents after out v⌝ ∗
        receiver h f ∗ runtime after (pending out)))%I.

  Lemma run_known entry h f w b :
    inspect m w f = Some b ->
    get_spec entry -∗ receiver h f -∗ runtime w None -∗
    run entry h (λ v, ⌜represents w (Returned (project b)) v⌝ ∗
      receiver h f ∗ runtime w None)%I.
  Proof.
    iIntros (Hview) "#Hapi Hf Hw". iApply (run_wand with "(Hapi Hf Hw)").
    iIntros (v) "H". iDestruct "H" as (out after [Hget Hrep]) "[Hf Hw]".
    rewrite (get_known _ _ _ _ _ Hview) in Hget. destruct Hget as [-> ->]. by iFrame.
  Qed.

  Lemma run_invalid entry h f w :
    inspect m w f = None ->
    get_spec entry -∗ receiver h f -∗ runtime w None -∗
    run entry h (λ v, ∃ e after, ⌜wrong_type m f w e after ∧ represents after (Raised e) v⌝ ∗
      receiver h f ∗ runtime after (Some e))%I.
  Proof.
    iIntros (Hnone) "#Hapi Hf Hw". iApply (run_wand with "(Hapi Hf Hw)").
    iIntros (v) "H". iDestruct "H" as (out after [Hget Hrep]) "[Hf Hw]".
    rewrite (wrong_receiver _ _ _ _ Hnone) in Hget.
    destruct Hget as [e [-> Herr]]. iExists e, after. by iFrame.
  Qed.
End Functions.

(* For a direct, unwrapped call, knowledge of the prototype and the
   behavior of the retrieved code must come from the caller. Self can
   be an absent value or an object borrowed from the function. *)
Section Direct.
  Context {Σ : gFunctors} {W O E Self H : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable argument : H -> O -> iProp Σ.
  Variable denotes : W -> option O -> Self -> Prop.
  Variable invoke : option O -> O -> effect W O E.

  Definition one_arg_spec (entry : binding Σ (Self * H) (api_result O E)) :=
    (□ ∀ s p self x w, ⌜denotes w self s⌝ -∗ argument p x -∗ runtime w None -∗
      run_effect runtime entry (s,p) (invoke self x) w (λ _ _, argument p x))%I.
End Direct.
