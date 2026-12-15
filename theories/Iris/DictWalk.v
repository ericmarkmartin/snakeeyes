From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Collections DictWalk.
From SnakeEyes.Iris Require Import Contract.

Local Open Scope Z_scope.

Section Walk.
  Context {Σ : gFunctors} {W O E H L V : Type}.
  Variable model : walk_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable limit : Z.
  Variable number : L -> Z -> iProp Σ.
  (* No saved contents means the caller chose to omit this output.
     If no item is written the initial contents must be preserved. *)
  Variable output : L -> option V -> W -> option O -> iProp Σ.

  Definition walk_post p pos key value k0 v0 obj w err xs i (found : bool) : iProp Σ :=
    (receiver p obj ∗ runtime w err ∗
      match dict_next xs i with
      | None => ⌜found = false⌝ ∗ number pos i ∗
          output key k0 w None ∗ output value v0 w None
      | Some (j,(k,v)) => ⌜found = true⌝ ∗ number pos j ∗
          output key k0 w (Some k) ∗ output value v0 w (Some v)
      end)%I.

  Definition walk_spec (entry : binding Σ (H * L * L * L) bool) :=
    (□ ∀ p pos key value k0 v0 obj w err xs i,
      ⌜positions model w obj = Some xs⌝ -∗ ⌜Z.of_nat (length xs) <= limit⌝ -∗
      receiver p obj -∗ runtime w err -∗ number pos i -∗
      output key k0 w None -∗ output value v0 w None -∗
      run entry (p,pos,key,value) (walk_post p pos key value k0 v0 obj w err xs i))%I.

  Definition generic_keyword_spec (entry : binding Σ H (api_result unit E)) :=
    unary_spec runtime receiver (validate_keywords model) entry.

  Definition generic_proxy_spec (entry : binding Σ H (api_result O E)) :=
    unary_spec runtime receiver (make_proxy model) entry.

  Lemma run_keywords entry p d w :
    generic_keyword_spec entry -∗ receiver p d -∗ runtime w None -∗
    run entry p (λ out, receiver p d ∗
      match out with
      | Returned _ => runtime w None ∗
        ⌜∃ pairs, entries (collections model) w d = Some pairs /\
           ∀ k v, In (k,v) pairs -> is_string model w k = true⌝
      | Raised e => ∃ after, ⌜keyword_error model d w e after⌝ ∗ runtime after (Some e)
      end)%I.
  Proof.
    iIntros "Hapi Hp Hw". iApply (run_unary with "Hapi Hp Hw").
    iIntros (out after Hrun) "$ Hw". destruct out as [[]|e].
    - destruct (keyword_success _ _ _ _ Hrun) as [-> Hkeys]. by iFrame.
    - unfold validate_keywords in Hrun. destruct (valid_keywords model w d).
      + destruct Hrun as [Hbad _]. discriminate.
      + destruct Hrun as (e' & He & Herror). inversion He; subst. iExists after. by iFrame.
  Qed.
End Walk.
