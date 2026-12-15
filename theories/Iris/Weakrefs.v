From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Weakrefs WeakCapture WeakStorage.
From SnakeEyes.Iris Require Import Contract Effects Reference Observation ObjectCall OptionalObject
  Temporary Ownership.
Require SnakeEyes.Iris.WeakCleanup.

Section Weakrefs.
  Context {Σ : gFunctors} {W O E H V : Type}.
  Variable model : weak_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable argument : H -> option O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> H.

  Definition weak_new_spec k (entry : binding Σ (H * H) (api_result O E)) : iProp Σ :=
    (□ ∀ p q obj raw cb w, ⌜callback_input model w raw cb⌝ -∗
      receiver p obj -∗ argument q raw -∗ runtime w None -∗
      run_effect runtime entry (p,q) (make_weak model k obj cb) w
        (λ _ _, receiver p obj ∗ argument q raw))%I.

  Definition weak_borrow_spec :=
    observation_spec runtime receiver (λ _ _, True%type) (read_weak model BorrowTarget)
      (λ w out, current_borrow denotes live address w (encode_result (legacy_value model) None out).1).

  Definition weak_get_spec := unary_spec runtime receiver (read_weak model AcquireTarget).

  Lemma run_dead_borrow entry p ref w info :
    weak_view model w ref = Some info -> target info = None ->
    weak_borrow_spec entry -∗ receiver p ref -∗ runtime w None -∗
    run entry p (λ v, receiver p ref ∗ ⌜live w (py_none model)⌝ ∗
      ⌜denotes v (Some (address w (py_none model)))⌝ ∗ runtime w None)%I.
  Proof.
    iIntros (Hinfo Htarget) "Hapi Hp Hw".
    iPoseProof (observed_known runtime receiver (λ _ _, True%type) (read_weak model BorrowTarget)
      (λ w out, current_borrow denotes live address w (encode_result (legacy_value model) None out).1)
      entry p ref w (Returned None) w I with "Hapi Hp Hw") as "H".
    { by rewrite /read_weak Hinfo Htarget. }
    iApply (run_wand with "H"). iIntros (v) "($ & %Hv & $)". iPureIntro. done.
  Qed.

  Lemma run_target entry p ref w info :
    weak_view model w ref = Some info ->
    weak_get_spec entry -∗ receiver p ref -∗ runtime w None -∗
    run entry p (λ out, ⌜out = Returned (target info)⌝ ∗ receiver p ref ∗ runtime w None)%I.
  Proof.
    iIntros (Hinfo) "Hapi Hp Hw".
    iApply (run_unary_known runtime receiver _ entry p ref w (Returned (target info)) w
      with "Hapi Hp Hw"). by rewrite /read_weak Hinfo.
  Qed.

  Variable cleanup : cleanup_model W O E.
  Variable deallocating cleared : H -> O -> iProp Σ.

  Definition weak_clear_spec (entry : binding Σ H unit) : iProp Σ :=
    (□ ∀ p obj w err, deallocating p obj -∗ runtime w err -∗ run entry p
      (λ _, cleared p obj ∗ ∃ after, ⌜clear_weakrefs cleanup obj w after⌝ ∗ runtime after err))%I.

  Lemma run_clear entry p obj w err :
    weak_clear_spec entry -∗ deallocating p obj -∗ runtime w err -∗
    run entry p (λ _, cleared p obj ∗ ∃ after, ⌜detached (weak cleanup) obj after⌝ ∗
      runtime after err)%I.
  Proof.
    iIntros "#Hapi Hp Hw".
    iApply (run_wand with "(Hapi Hp Hw)"). iIntros (_) "[$ H]".
    iDestruct "H" as (after [_ Hdetached]) "Hw". iExists after. by iFrame.
  Qed.

  Variable owns : H -> O -> iProp Σ.
  Variable test : H -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.

  Definition capture_post k p obj w v :=
    (receiver p obj ∗ owned_post runtime denotes owns (capture model release k obj w) v)%I.

  (* No world-changing call intervenes between obtaining the weak
     reference and locking it. The lock must return a strong owner of
     the original object, even when the constructor reused a weakref. *)
  Lemma run_capture make lock drop k p obj w :
    unary_spec runtime receiver (unobserved model k) (owned_binding denotes owns make) -∗
    optional_spec runtime receiver denotes owns (read_weak model AcquireTarget) lock -∗
    release_spec runtime denotes owns release drop -∗ object_loan receiver owns test -∗
    receiver p obj -∗ runtime w None -∗
    run make p (λ v,
      (⌜denotes v None⌝ ∗ ∀ z, ⌜denotes z None⌝ -∗ capture_post k p obj w z) ∨
      (∃ h, ⌜denotes v (Some h)⌝ ∗ test h ∗ run lock h (λ r,
        ⌜∃ value, denotes r value⌝ ∗ run drop v (λ _, capture_post k p obj w r))))%I.
  Proof.
    iIntros "#Hmake #Hlock Hdrop Hloan Hp Hw".
    iPoseProof ("Hmake" with "Hp Hw") as "H".
    iApply (run_temporary runtime receiver owns denotes test release make lock drop
      id p w (receiver p obj) (unobserved model k obj) (λ _, succeed obj)
      (capture_post k p obj w) with "H Hdrop Hloan [] []").
    - iIntros (h ref mid Hnew) "Href Hp Hw".
      iApply (run_wand lock with "(Hlock Href Hw)"). iIntros (v) "[Href H]".
      iDestruct "H" as (out after Hread) "[Hobj Hw]".
      destruct (read_created model k obj None w ref mid _ out after Hnew Hread) as [-> ->].
      iExists (Returned obj). iFrame "Hobj". iExists mid. iFrame. by iPureIntro.
    - iIntros (r) "Hp H". by iFrame.
  Qed.
End Weakrefs.

Section Storage.
  Context {E : Type} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (weak_link Id)}.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ex : E -> Id.
  Variable rest : weak_world Id -> option E -> iProp Σ.
  Variable model : cleanup_model (weak_world Id) Id E.
  Variable deallocating : Id -> iProp Σ.

  (* The object-graph cleanup implementation uses identifiers as its
     own handles. Its deallocator and retired resources instantiate
     precisely the two state-specific predicates in the interface. *)
  Lemma clear_storage_equiv entry :
    Iris.WeakCleanup.clear_spec γ κ ex rest model deallocating entry ⊣⊢
    weak_clear_spec (Iris.WeakCleanup.weak_runtime γ κ ex rest) model
      (λ p obj, ⌜p = obj⌝ ∗ deallocating obj)%I (λ p obj, ⌜p = obj⌝ ∗ retired γ obj)%I entry.
  Proof.
    iSplit.
    - iIntros "#H !>" (p obj w err) "[-> Hp] Hw".
      iApply (run_wand with "(H Hp Hw)"). iIntros (_) "Hpost".
      iDestruct "Hpost" as (after Hclear) "[Hret Hw]". iSplitL "Hret"; first by iFrame.
      iExists after. by iFrame.
    - iIntros "#H !>" (obj w err) "Hp Hw".
      iPoseProof ("H" $! obj obj w err with "[Hp] Hw") as "Hrun"; first by iFrame.
      iApply (run_wand with "Hrun"). iIntros (_) "[[_ Hret] Hpost]".
      iDestruct "Hpost" as (after Hclear) "Hw". iExists after. by iFrame.
  Qed.
End Storage.
