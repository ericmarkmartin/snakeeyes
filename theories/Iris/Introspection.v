From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text StringBuffers Alias Introspection.
From SnakeEyes.Iris Require Import Contract StringBuffers.

Section Directory.
  Context {Σ : gFunctors} {W Slot E H : Type} `{Countable Id}.
  Variable m : dir_model W Id Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable argument : H -> option Id -> iProp Σ.

  Definition dir_spec := unary_spec runtime argument (directory m).
End Directory.

Section Alias.
  Context {Σ : gFunctors} {W O E H : Type}.
  Variable m : alias_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.

  Definition inputs (handles : H * H) (args : O * O) :=
    (receiver handles.1 args.1 ∗ receiver handles.2 args.2)%I.

  Definition alias_spec :=
    unary_spec runtime inputs (λ args, create_alias m args.1 args.2).

  Lemma known_tuple entry p q src arg w :
    (forall x first, allocate m w (Returned x) first -> exists items, tuple_items m first arg = Some items) ->
    alias_spec entry -∗ receiver p src -∗ receiver q arg -∗ runtime w None -∗
    run entry (p,q) (λ out, receiver p src ∗ receiver q arg ∗ ∃ after,
      ⌜create_alias m src arg w out after⌝ ∗ runtime after (pending_error out) ∗
      ⌜match out with
       | Returned x => exists state, alias_at m after x = Some state /\ origin state = src /\
                         arguments state = arg /\ parameters state = None
       | Raised _ => True
       end⌝).
  Proof.
    iIntros (Htup) "#Hapi Hp Hq Hw".
    iPoseProof ("Hapi" $! (p,q) (src,arg) w with "[$Hp $Hq] Hw") as "Hcall".
    iApply (run_wand with "Hcall"). iIntros (out) "H".
    iDestruct "H" as (after Hresult) "[[Hp Hq] Hw]". simpl in *.
    iFrame "Hp Hq". iExists after. iFrame. iPureIntro. split; first done.
    destruct out as [x|e]; last done. exact (reuse_tuple m src arg w x after (Htup x) Hresult).
  Qed.
End Alias.

Section Diagnostics.
  Context {Σ : gFunctors} {W O B E H V : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable read : B -> text -> V -> iProp Σ -> iProp Σ.
  Variable absent : V -> Prop.
  Variable strings : buffer_model W O B E.
  Variable inspect : W -> O -> function_info O B.

  Definition func_name_spec (entry : binding Σ H V) :=
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗ run entry p (λ v,
       receiver p x ∗ ∃ out after, ⌜function_name strings inspect w x out after⌝ ∗
         borrowed runtime read absent out after v))%I.

  Definition func_desc_spec (entry : binding Σ H V) :=
    (□ ∀ p x w err, receiver p x -∗ runtime w err -∗ run entry p (λ v,
       receiver p x ∗ ∃ k, read k (diagnostic_suffix (inspect w x)) v (runtime w err)))%I.
End Diagnostics.
