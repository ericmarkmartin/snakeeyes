From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text ModulePublish.
From SnakeEyes.Iris Require Import Contract Effects ObjectCall Reference Loan Temporary
  ImportExecution ByteBinding.

Section Publish.
  Context {Σ : gFunctors} {W O E S H V : Type}.
  Variable p : profile W O E.
  Variable valid : W -> O -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owns : H -> O -> iProp Σ.
  Variable bytes : S -> text -> iProp Σ.
  Variable path : S -> option text -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.
  Variable compile : binding Σ (S * S) V.
  Variable invoke : binding Σ (S * H * S * S) V.
  Variable drop : binding Σ V unit.

  (* Keep both inputs live until the temporary is released. The
     readiness obligation concerns the actual post-compilation state. *)
  Theorem run_publish h q null source key w (Φ : V -> iProp Σ) :
    ready p valid ->
    unary_spec runtime (pair_resources bytes bytes) (make p)
      (owned_binding denotes owns compile) -∗
    spec (module_ops p) valid runtime receiver bytes path NoPaths
      (owned_binding denotes owns invoke) -∗
    release_spec runtime denotes owns (release_code p) drop -∗ object_loan receiver owns test -∗
    path null None -∗ path null None -∗ bytes h source -∗ bytes q key -∗ runtime w None -∗
    (∀ v,bytes h source -∗ bytes q key -∗
      owned_post runtime denotes owns (publish p (source,key) w) v -∗ Φ v) -∗
    run compile (h,q) (λ v,
      (⌜denotes v None⌝ ∗ ∀ z,⌜denotes z None⌝ -∗ Φ z) ∨
      (∃ code,⌜denotes v (Some code)⌝ ∗ test code ∗
         run invoke (q,code,null,null) (λ r,⌜∃ value,denotes r value⌝ ∗ run drop v (λ _,Φ r))))%I.
  Proof.
    iIntros (Hready) "#Hmake #Hinvoke Hdrop Hloan Hpath Hcache Hs Hn Hw Hfinish".
    iPoseProof ("Hmake" $! (h,q) (source,key) w with "[Hs Hn] Hw") as "Hcompile"; first by iFrame.
    iApply (run_temporary runtime receiver owns denotes test (release_code p) compile invoke drop
      (λ code,(q,code,null,null)) (h,q) w (bytes h source ∗ bytes q key)%I
      (make p (source,key)) (call p (source,key)) Φ
      with "Hcompile Hdrop Hloan [Hpath Hcache] [Hfinish]").
    - iIntros (code co mid Hc) "Hco [Hs Hn] Hw". have Hv := Hready _ _ _ _ Hc.
      iPoseProof ("Hinvoke" $! q code null null key co None None mid
        with "[] Hn Hco Hpath Hcache Hw") as "H"; first by iPureIntro; repeat split; done.
      iApply (run_effect_wand with "H"). iIntros (out after _) "(Hn & Hco & _)". by iFrame.
    - iIntros (r) "[Hs Hn] Hr". by iApply ("Hfinish" with "Hs Hn Hr").
  Qed.
End Publish.
