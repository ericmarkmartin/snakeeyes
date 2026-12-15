From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Modules ImportCache.
From SnakeEyes.Iris Require Import Contract Reference OptionalObject.

Section Cache.
  Context {Σ : gFunctors} {W O P E H V B : Type}.
  Variable m : cache W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> H.
  Variable name : B -> text -> iProp Σ.

  Definition table_spec (entry : binding Σ unit V) : iProp Σ :=
    (□ ∀ w err, runtime w err -∗ run entry tt (λ v,
      ⌜current_borrow denotes live address w (Some (table m w)) v⌝ ∗ runtime w err))%I.

  Definition get_spec :=
    optional_spec runtime receiver denotes owned (get_module m).

  Definition add_spec :=
    borrowed_spec runtime receiver denotes (add_module m) live address.

  Definition bytes_spec :=
    borrowed_spec runtime name denotes (add_bytes m false) live address.

  Definition ref_spec :=
    unary_spec runtime name (add_bytes m true).

  (* Python None is a successful lookup of an actual object. *)
  Lemma run_stored_none entry p x w :
    (forall r mid, find m x w r mid -> r = Returned (Some (none_value (module_ops m))) /\ mid = w) ->
    get_spec entry -∗ receiver p x -∗ runtime w None -∗
    run entry p (λ v, receiver p x ∗
      optional_owned denotes owned (Some (none_value (module_ops m))) v ∗ runtime w None)%I.
  Proof.
    iIntros (Hfind) "#Hapi Hp Hw".
    iApply (run_wand with "(Hapi Hp Hw)"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hrun) "[Href Hw]".
    destruct (stored_none _ _ _ _ _ Hfind Hrun) as [-> ->]. by iFrame.
  Qed.

  Variable test : V -> bool -> iProp Σ.

  Definition acquired p x w v :=
    on_miss runtime receiver denotes owned (get_module m) (add_module m) p x w v.

  Lemma run_get_or_add get check add promote p x w :
    get_spec get -∗ indicator_spec runtime test check -∗ test_spec denotes owned test -∗
    add_spec add -∗ promote_spec runtime denotes owned live address promote -∗
    receiver p x -∗ runtime w None -∗
    run get p (λ v,
      (test v true ∗ acquired p x w v) ∨
      (test v false ∗ run check tt (λ flag,
        (test flag true ∗ ∀ null, ⌜denotes null None⌝ -∗ acquired p x w null) ∨
        (test flag false ∗ run add p (λ b, run promote b (acquired p x w))))))%I.
  Proof.
    iIntros "Hget Hcheck Htest Hadd Hpromote Hp Hw".
    iPoseProof (run_acquire runtime receiver denotes owned (add_module m) live address
      add promote with "Hadd Hpromote") as "Hfallback".
    iApply (run_on_miss runtime receiver denotes owned (get_module m) (add_module m)
      test get check (acquire add promote) p x w with "Hget Hcheck Htest Hfallback Hp Hw").
  Qed.
End Cache.
