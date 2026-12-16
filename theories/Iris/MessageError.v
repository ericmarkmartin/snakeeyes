From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Exception Errors Raise FormattedErrors.
From SnakeEyes.Iris Require Import Contract Effects Bind Reference ObjectCall ReuseInput Raise MessageProduction.
Require SnakeEyes.Iris.Indicator SnakeEyes.Iris.BuildCall.

Section Exception.
  Context {Σ : gFunctors} {W O E H F B X : Type}.
  Variable m : error_format W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable fmt : F -> X -> iProp Σ.
  Variable source : B -> X -> iProp Σ.
  Variable loan : X -> iProp Σ.
  Variable message : X -> effect W O E.
  Local Notation given := (inputs fmt source loan).
  Local Notation entry := (binding Σ (H * F * B) unit).

  Definition spec (call : entry) :=
    (□ ∀ h f b cls x saved w, receiver h cls -∗ given f b x -∗ runtime w saved -∗
      run call (h,f,b) (λ _, receiver h cls ∗ given f b x ∗ pending_post runtime (raise_message m cls (message x)) saved w))%I.

  Section Implementation.
    Context {L R : Type}.
    Variable denotes : R -> option L -> Prop.
    Variable owns : L -> O -> iProp Σ.
    Variable test : L -> iProp Σ.
    Variable reset : binding Σ unit unit.
    Variable make : binding Σ (F * B) R.
    Variable set : binding Σ (H * L) unit.
    Variable drop : binding Σ L unit.

    (* Some implementations keep only an object ID in the ownership
       token. The post-rendering heap then justifies the handle test. *)
    Definition test_spec :=
      (□ ∀ l msg w, owns l msg -∗ runtime w None -∗
        test l ∗ owns l msg ∗ runtime w None)%I.

    Lemma test_from_owned : owned_test owns test -∗ test_spec.
    Proof.
      iIntros "#Htest !>" (l msg w) "Hmsg $". by iApply "Htest".
    Qed.

    (* The class is tested in the state produced by formatting.
       Rendering may have changed its validity. *)
    Definition set_spec :=
      (□ ∀ h cls l msg w, receiver h cls -∗ owns l msg -∗ runtime w None -∗
        run set (h,l) (λ _, receiver h cls ∗ owns l msg ∗
          pending_post runtime (install m cls) msg w))%I.
    Definition release_spec :=
      (□ ∀ l msg e w, owns l msg -∗ runtime w (Some e) -∗ run drop l (λ _,
        ∃ after, ⌜release_message (exceptions_api m) msg e w after⌝ ∗ runtime after (Some e)))%I.

    (* Keep the actual result handle until its last use. The setter
       and release must receive the same handle that passed the test. *)
    Definition branch (h : H) (r : R) : program Σ unit.
    Proof.
      refine {| run := λ _ Φ,
        ((⌜denotes r None⌝ ∗ Φ tt) ∨
         (∃ l, ⌜denotes r (Some l)⌝ ∗ test l ∗ run set (h,l) (λ _, run drop l Φ)))%I |}.
      iIntros (u Φ Ψ) "[[Hr H]|H] Hk".
      - iLeft. iFrame. by iApply "Hk".
      - iRight. iDestruct "H" as (l) "(Hr & Ht & H)".
        iExists l. iFrame. iApply (run_wand with "H"). iIntros (_) "H".
        by iApply (run_wand with "H Hk").
    Defined.

    Definition implement : entry :=
      dispatch (λ a, invoke reset tt (λ _, invoke make (a.1.2,a.2) (branch a.1.1))).

    Theorem from_services :
      Indicator.clear_spec runtime (clear m) reset -∗
      BuildCall.spec runtime fmt source loan loan message (owned_binding denotes owns make) -∗
      test_spec -∗ set_spec -∗ release_spec -∗ spec implement.
    Proof.
      iIntros "#Hreset #Hmake #Htest #Hset #Hdrop !>" (h f b cls x saved w)
        "Hcls (Hf & Hb & Hin) Hw".
      iApply (run_wand with "(Hreset Hw)"). iIntros (_) "H".
      iDestruct "H" as (ready Hreset) "Hw".
      iPoseProof ("Hmake" $! f b x ready with "Hf Hb Hin Hw") as "H".
      iApply (run_wand make with "H"). iIntros (v) "H".
      iDestruct "H" as (out) "[Href H]".
      iDestruct "H" as (made Hmade) "[Hin Hw]". destruct out as [msg|e].
      - iRight. iDestruct "Href" as (l Hv) "Hmsg".
        iDestruct ("Htest" with "Hmsg Hw") as "(Ht & Hmsg & Hw)". iExists l.
        iSplit; first done. iFrame "Ht".
        iApply (run_wand with "(Hset Hcls Hmsg Hw)"). iIntros (_) "(Hcls & Hmsg & H)".
        iDestruct "H" as (e mid Hset) "Hw".
        iApply (run_wand with "(Hdrop Hmsg Hw)"). iIntros (_) "H".
        iDestruct "H" as (final Hdrop) "Hw".
        iFrame "Hcls Hin". iExists e,final. iFrame "Hw". iPureIntro.
        exists ready. split; first done. right. exists msg,made. split; first done. by exists mid.
      - iLeft. iFrame "Href Hcls Hin". iExists e,made. iFrame "Hw". iPureIntro.
        exists ready. split; first done. by left.
    Qed.
  End Implementation.

  Context {V : Type}.
  Variable reference : option E -> V -> iProp Σ.
  Definition captured h f b cls x saved w v :=
    (receiver h cls ∗ given f b x ∗ ∃ e after,
      ⌜raise_message m cls (message x) saved w e after⌝ ∗
      reference (Some e) v ∗ runtime after None)%I.

  Lemma take_error call take h f b cls x saved w :
    spec call -∗ take_spec runtime reference take -∗
    receiver h cls -∗ given f b x -∗ runtime w saved -∗
    run call (h,f,b) (λ _, run take tt (captured h f b cls x saved w)).
  Proof.
    iIntros "#Hcall #Htake Hcls Hin Hw".
    iApply (run_wand with "(Hcall Hcls Hin Hw)"). iIntros (_) "(Hcls & Hin & H)".
    iDestruct "H" as (e after Hraise) "Hw".
    iApply (run_wand with "(Htake Hw)"). iIntros (v) "[He Hw]".
    iFrame "Hcls Hin". iExists e,after. by iFrame.
  Qed.
End Exception.
