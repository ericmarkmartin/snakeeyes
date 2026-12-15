From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects BufferLayout BufferOrder BufferAccess
  BufferCopy CopyData.
From SnakeEyes.Iris Require Import Contract.
Local Open Scope Z_scope.

Section Image.
  Context {Σ : gFunctors} {W E B A P N : Type}.
  Variable fail : copy_error -> W -> E -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable size tag : N -> Z -> Prop.
  Variable image : P -> buffer B -> Z -> list A -> iProp Σ.
  Variable flat : P -> list A -> iProp Σ.
  Local Notation entry := (binding Σ (P * P * N * N) (api_result unit E)).

  (* The binding orders arguments and interprets the view image in
     the requested traversal order. The image and the flat storage
     must be independently accessible for the duration of the call. *)
  Definition transfer_spec dir (api : entry) :=
    (□ ∀ p q len code b n order xs ys w,
       ⌜size len n ∧ tag code order ∧ suitable dir (layout b) n order ∧
        (dir = Scatter -> readonly b = false) ∧
        Z.of_nat (length xs) = byte_count (layout b) ∧ Z.of_nat (length ys) = n⌝ -∗
       image p b (copy_order order (layout b)) xs -∗ flat q ys -∗ runtime w None -∗
       run api (p,q,len,code) (λ out, ∃ after,
         ⌜copy_action fail dir (layout b) n order w out after⌝ ∗ runtime after (pending out) ∗
         let data := outcome_image dir (transfer_size dir (layout b) n order) xs ys out in
         image p b (copy_order order (layout b)) data.1 ∗ flat q data.2))%I.

  (* The caller can use different storage capabilities in a more
     general binding. This client owns both arrays exclusively. *)
  Lemma full_transfer dir api p q len code b xs ys w :
    let g := layout b in
    let n := byte_count g in
    size len n -> tag code c_order -> suitable Scatter g n c_order ->
    readonly b = false -> Z.of_nat (length xs) = n -> Z.of_nat (length ys) = n ->
    transfer_spec dir api -∗ image p b c_order xs -∗ flat q ys -∗ runtime w None -∗
    run api (p,q,len,code) (λ out, ∃ after,
      ⌜copy_action fail dir g n c_order w out after⌝ ∗ runtime after (pending out) ∗
      match out with
      | Raised _ => image p b c_order xs ∗ flat q ys
      | Returned _ =>
          let data := match dir with Gather => xs | Scatter => ys end in
          image p b c_order data ∗ flat q data
      end)%I.
  Proof.
    iIntros (g n Hn Hcode Hok Hro Hxs Hys) "#Hapi Hxs Hys Hw".
    have Hdir : suitable dir g n c_order.
    { destruct Hok as (Hvalid & Hd & Ho & Hlen & Hguard).
      split; first done. split; first done. split; first done. split; first done.
      intros _ Hslow. by apply Hguard. }
    iPoseProof ("Hapi" $! p q len code b n c_order xs ys w with "[] Hxs Hys Hw") as "Hrun".
    { iPureIntro. split; first done. split; first done. split; first done. auto. }
    iApply (run_wand with "Hrun"). iIntros (out) "H".
    iDestruct "H" as (after Hcopy) "[Hw Hdata]". iExists after. iFrame "Hw". iSplit; first done.
    destruct out as [[]|e]; last done.
    rewrite (transfer_exact _ _ _ Hdir) /outcome_image /changed.
    destruct dir.
    - rewrite (overwrite_all _ _ _ Hxs Hys). done.
    - rewrite (overwrite_all _ _ _ Hys Hxs). done.
  Qed.
End Image.

Section Objects.
  Context {Σ : gFunctors} {W O B K T E H : Type}.
  Variable m : copy_model W O B K T E.
  Variable limit : Z.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.

  Definition copy_spec (api : binding Σ (H * H) (api_result unit E)) :=
    (□ ∀ h k dst src w, ⌜safe_copy m limit dst src w⌝ -∗
       receiver h dst -∗ receiver k src -∗ runtime w None -∗ run api (h,k) (λ out,
       receiver h dst ∗ receiver k src ∗ ∃ after,
       ⌜copy_data m dst src w out after⌝ ∗ runtime after (pending out)))%I.
End Objects.
