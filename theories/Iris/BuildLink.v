From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed BuildValue BuildGroup BuildMap BuildPlan.
From SnakeEyes.Iris Require Import Contract Effects Bind Methods ObjectCall Publication
  BuildJob BuildDrain BuildGroup BuildMap BuildPlan BuildCall.
Require SnakeEyes.Iris.BuildInput.

(* A describes a leaf in the proof. D is the information the worker
   actually receives, for example a function and a context pointer.
   The same worker must validate every admissible description. *)
Section Link.
  Context {Σ : gFunctors} {W O E R A D V H : Type}.
  Variable m : build_model W O E.
  Variable replace : E -> E -> W -> W -> Prop.
  Variable arrays : array_kind -> sequence W O E R.
  Variable maps : mapping W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable raised : E -> iProp Σ.
  Variable private : array_kind -> R -> nat -> iProp Σ.
  Variable svc : services Σ O E.
  Variable seq : array_kind -> entries Σ O E R.
  Variable dict : dict_entries Σ O E.
  Local Notation result := (api_result O E).
  Variable singleton : program Σ result.
  Variable denotes : V -> option H -> Prop.
  Variable owns : H -> O -> iProp Σ.
  Variable to_value : binding Σ result V.
  Variable erase : A -> D.
  Variable convert : D -> program Σ result.
  Variable effect_of : A -> effect W O E.
  Variable before after : A -> iProp Σ.

  Definition leaf a := Job (effect_of a) (convert (erase a)) (after a).
  Definition inputs p := ([∗ list] a ∈ leaves p, before a)%I.
  Definition outputs p := ([∗ list] a ∈ leaves p, after a)%I.
  Definition builder : binding Σ (plan D) result :=
    owned_binding denotes owns (publish_binding (machine svc seq dict singleton convert) to_value).

  Definition convert_spec := (□ ∀ a, before a -∗ ready runtime hold (leaf a))%I.
  Local Notation service := (services_spec m replace arrays maps runtime hold raised private svc seq dict).
  Local Notation run_tree := (evaluate m replace arrays maps effect_of).

  Lemma prepare_all p :
    convert_spec -∗ inputs p -∗ prepared runtime hold (leaf <$> leaves p).
  Proof.
    iIntros "#H Hin". rewrite /prepared big_sepL_fmap.
    iApply (big_sepL_impl with "Hin"). iIntros "!>" (i a _) "Ha". by iApply "H".
  Qed.

  Theorem worker :
    □ service -∗ □ ready runtime hold (none m singleton) -∗
    publication_spec runtime hold denotes owns to_value -∗
    convert_spec -∗ make_spec runtime inputs outputs run_tree (transform erase) builder.
  Proof.
    iIntros "#Hsvc #Hnone #Hpub #Hleaf !>" (p w) "Hin Hw".
    iPoseProof (prepare_all p with "Hleaf Hin") as "Hjobs".
    iPoseProof (run_plan m replace arrays maps runtime hold raised private svc seq dict
      singleton leaf denotes owns to_value p w with "Hsvc Hnone Hpub Hjobs Hw") as "H".
    have He := erase_plan m replace arrays maps svc seq dict singleton leaf
      erase convert p (λ _, eq_refl).
    iEval (rewrite /run_effect /owned_binding /publish_binding /= He) in "H".
    iApply (run_effect_wand runtime builder (transform erase p) (run_tree p) w
      (λ _ _, returned (leaf <$> leaves p)) (λ _ _, outputs p) with "H").
    iIntros (out final _) "Hout".
    by iEval (rewrite /returned big_sepL_fmap) in "Hout".
  Qed.

  Context {F B : Type}.
  Variable format : F -> plan A -> iProp Σ.
  Variable source : B -> plan A -> iProp Σ.

  Theorem link read :
    read_spec format source (transform erase) read -∗
    □ service -∗ □ ready runtime hold (none m singleton) -∗
    publication_spec runtime hold denotes owns to_value -∗ convert_spec -∗
    spec runtime format source inputs outputs run_tree (BuildInput.implement read builder).
  Proof.
    iIntros "Hread Hsvc Hnone Hpub Hleaf".
    iApply (from_read runtime format source inputs outputs run_tree (transform erase)
      with "Hread"). by iApply (worker with "Hsvc Hnone Hpub Hleaf").
  Qed.
End Link.
