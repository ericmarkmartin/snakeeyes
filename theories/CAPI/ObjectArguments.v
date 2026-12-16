From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result EffectTrace VectorCall VariadicCalls ObjectArguments.
From SnakeEyes.Iris Require Import ArgumentList ObjectArguments.
From SnakeEyes.CAPI Require Import Reference ObjectCall BuildValue VariadicCalls.

Section C.
  Context {W Key Slot E : Type} `{Countable Id, !refinedcG Σ}.
  Variable v : vector_model W Id Key Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receive owned : loc -> Id -> iProp Σ.
  Local Notation spec := (object_arguments v runtime (live receive)).

  Definition sentinel_api kind arity api :=
    spec kind arity (object_binding owned (with_sentinel api)).
  Definition sentinel_client kind arity client :=
    spec kind arity (object_binding owned (without_sentinel client)).

  Lemma api_exact m kind arity api :
    vectors m = v ->
    sentinel_api kind arity api ⊣⊢ objects_api m runtime receive owned kind arity api.
  Proof. exact (objects_exact v runtime (live receive) m kind arity (object_binding owned (with_sentinel api))). Qed.

  Lemma client_exact m kind arity client :
    vectors m = v ->
    sentinel_client kind arity client ⊣⊢ objects_client m runtime receive owned kind arity client.
  Proof. exact (objects_exact v runtime (live receive) m kind arity (object_binding owned (without_sentinel client))). Qed.

  Lemma wp_known kind arity client (args loans : list (loc * Id)) w answer final :
    length args = arity -> covers loans args -> allowed v kind w args.*2 ->
    effect_at (invoke_objects v kind args.*2) w answer final ->
    sentinel_client kind arity client -∗ borrowed_list (live receive) loans -∗ runtime w None -∗
    WP without_sentinel client args.*1 {{ out,
      borrowed_list (live receive) loans ∗ new_ref_result runtime owned answer final out }}.
  Proof.
    iIntros (Hcount Hloans Hok Htrace) "#Hclient Hl Hw".
    iPoseProof ("Hclient" $! args loans w with "[] Hl Hw") as "H"; first by iPureIntro.
    iApply (wp_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (r) "[Href H]". iDestruct "H" as (after Hstep) "[$ Hw]".
    destruct (proj1 (Htrace r after) Hstep) as [-> ->]. destruct answer; by iFrame.
  Qed.
End C.
