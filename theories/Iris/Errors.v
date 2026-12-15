From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Errors.
From SnakeEyes.Iris Require Import Contract Reference Raise.

Section Matching.
  Context {Σ : gFunctors} {W O E H : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable view : exception_view W O E.

  (* Both checks borrow their inputs and inspect the actual type
     hierarchy, without invoking a metaclass or consuming the error. *)
  Definition matches_spec (entry : binding Σ H bool) : iProp Σ :=
    (□ ∀ p target classes w e, ⌜targets view w target classes⌝ -∗
      receiver p target -∗ runtime w (Some e) -∗ run entry p (λ b,
        receiver p target ∗ ⌜b = accepts view w (class_of view w e) classes⌝ ∗
        runtime w (Some e)))%I.

  Definition given_matches_spec (entry : binding Σ (H * H) bool) : iProp Σ :=
    (□ ∀ p q obj cls target classes w err,
      ⌜given_class view w obj cls⌝ -∗ ⌜targets view w target classes⌝ -∗
      receiver p obj -∗ receiver q target -∗ runtime w err -∗ run entry (p,q) (λ b,
        receiver p obj ∗ receiver q target ∗ ⌜b = accepts view w cls classes⌝ ∗
        runtime w err))%I.

  Lemma run_matches_member entry p target classes w e :
    targets view w target classes ->
    class_valid view w (class_of view w e) -> In (class_of view w e) classes ->
    matches_spec entry -∗ receiver p target -∗ runtime w (Some e) -∗
    run entry p (λ b, receiver p target ∗ ⌜b = true⌝ ∗ runtime w (Some e))%I.
  Proof.
    iIntros (Ht Hv Hin) "#H Hp Hw".
    iApply (run_wand with "(H [//] Hp Hw)"). iIntros (b) "($ & -> & $)".
    iPureIntro. by apply accepts_member.
  Qed.
End Matching.

Section Raising.
  Context {Σ : gFunctors} {W O E H V : Type}.
  Variable model : error_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Let view := exceptions model.

  Definition set_none_spec (entry : binding Σ H unit) : iProp Σ :=
    (□ ∀ p cls w, ⌜class_valid view w cls⌝ -∗ receiver p cls -∗ runtime w None -∗
      run entry p (λ _, receiver p cls ∗ pending_post runtime (set_object model cls) None w))%I.

  Definition builtin_spec kind (entry : binding Σ unit unit) : iProp Σ :=
    (□ ∀ w, runtime w None -∗ run entry tt (λ _, pending_post runtime (set_builtin model) kind w))%I.

  Definition probe_post p q cls target w b : iProp Σ :=
    (receiver p cls ∗ receiver q target ∗ ∃ e after classes,
      ⌜set_object model cls None w e after⌝ ∗ ⌜targets view after target classes⌝ ∗
      ⌜b = accepts view after (class_of view after e) classes⌝ ∗ runtime after (Some e))%I.

  (* Normalization may run arbitrary code. Resolve the catch target
     against the resulting world, including on constructor failure. *)
  Lemma run_set_matches set check p q cls target w :
    class_valid view w cls ->
    (∀ e after, set_object model cls None w e after -> ∃ classes, targets view after target classes) ->
    set_none_spec set -∗ matches_spec runtime receiver view check -∗
    receiver p cls -∗ receiver q target -∗ runtime w None -∗
    run set p (λ _, run check q (probe_post p q cls target w)).
  Proof.
    iIntros (Hcls Htarget) "#Hset #Hcheck Hp Hq Hw".
    iApply (run_wand with "(Hset [//] Hp Hw)"). iIntros (_) "[Hp H]".
    iDestruct "H" as (e after Hset) "Hw".
    destruct (Htarget _ _ Hset) as [classes Hclasses].
    iApply (run_wand with "(Hcheck [//] Hq Hw)"). iIntros (b) "(Hq & %Hb & Hw)".
    iFrame "Hp Hq". iExists e, after, classes. by iFrame.
  Qed.

  (* Shared rule for a nullable object or a message string. The caller
     keeps both inputs even when building the exception fails. *)
  Context {A X : Type}.
  Variable argument : A -> X -> iProp Σ.
  Variable raise : O -> X -> W -> E -> W -> Prop.

  Definition set_with_spec (entry : binding Σ (H * A) unit) : iProp Σ :=
    (□ ∀ p q cls x w, ⌜class_valid view w cls⌝ -∗
      receiver p cls -∗ argument q x -∗ runtime w None -∗ run entry (p,q) (λ _,
        receiver p cls ∗ argument q x ∗ pending_post runtime (raise cls) x w))%I.

  Variable reference : option E -> V -> iProp Σ.

  Definition captured p q cls x w v : iProp Σ :=
    (receiver p cls ∗ argument q x ∗
      ∃ e after, ⌜raise cls x w e after⌝ ∗ reference (Some e) v ∗ runtime after None)%I.

  Lemma run_set_capture set take p q cls x w :
    class_valid view w cls ->
    set_with_spec set -∗ take_spec runtime reference take -∗
    receiver p cls -∗ argument q x -∗ runtime w None -∗
    run set (p,q) (λ _, run take tt (captured p q cls x w)).
  Proof.
    iIntros (Hcls) "#Hset #Htake Hp Hq Hw".
    iApply (run_wand with "(Hset [//] Hp Hq Hw)"). iIntros (_) "(Hp & Hq & H)".
    iDestruct "H" as (e after Hset) "Hw".
    iApply (run_wand with "(Htake Hw)"). iIntros (v) "[Href Hw]".
    iFrame "Hp Hq". iExists e, after. by iFrame.
  Qed.
End Raising.

Section Setters.
  Context {Σ : gFunctors} {W O E H P : Type}.
  Variable model : error_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.

  Definition set_object_spec (argument : H -> option O -> iProp Σ) :=
    set_with_spec model runtime receiver argument (set_object model).

  Definition set_string_spec (source : P -> text -> iProp Σ) :=
    set_with_spec model runtime receiver source (set_string model).
End Setters.
