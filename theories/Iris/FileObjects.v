From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Integral FileObjects.
From SnakeEyes.Iris Require Import Contract Reference ObjectCall.

Local Open Scope Z_scope.

Section FileObjects.
  Context {Σ : gFunctors} {W O E H V N A : Type}.
  Variable model : file_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable live : H -> option O -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable integer : V -> Z -> Prop.
  Variable name : N -> list Z -> iProp Σ.
  Variable request : A -> open_request -> iProp Σ.
  Local Notation result := (api_result O E).
  Local Notation status := (api_result unit E).

  Definition open_spec (entry : binding Σ A result) :=
    unary_spec runtime request (from_fd model) entry.

  Definition descriptor_spec maximum (entry : binding Σ H (api_result Z E)) :=
    unary_spec runtime receiver (file_descriptor model maximum) entry.

  Definition line_spec (entry : binding Σ (H * V) result) :=
    unary_spec runtime
      (λ p x, live p.1 x.1 ∗ ⌜integer p.2 x.2⌝)%I
      (λ x, get_line model x.1 x.2) entry.

  Definition object_spec (entry : binding Σ (H * H * V) status) :=
    unary_spec runtime
      (λ p x, live p.1.1 x.1.1 ∗ live p.1.2 x.1.2 ∗ ⌜integer p.2 x.2⌝)%I
      (λ x, write_object model x.1.1 x.1.2 x.2) entry.

  Definition text_spec (entry : binding Σ (N * H) status) : iProp Σ :=
    (unary_spec runtime
       (λ p x, name p.1 x.1 ∗ live p.2 x.2)%I
       (λ x, write_text model x.1 x.2 None) entry ∧
     (* A pre-existing error suppresses all reads and callbacks. *)
     □ ∀ p h w e, runtime w (Some e) -∗
       run entry (p,h) (λ out, ⌜out = Raised e⌝ ∗ runtime w (Some e)))%I.

  Lemma run_direct_fd maximum entry p x n w :
    integer_payload (integers model) w x = Some n ->
    is_bool model w x = false -> 0 <= n <= maximum ->
    descriptor_spec maximum entry -∗ receiver p x -∗ runtime w None -∗
    run entry p (λ out, ⌜out = Returned n⌝ ∗ receiver p x ∗ runtime w None)%I.
  Proof.
    iIntros (Hx Hb Hn) "Hentry Hp Hw".
    iApply (run_unary_known runtime receiver (file_descriptor model maximum) _ p x w (Returned n) w
      with "Hentry Hp Hw"). intros out after. by apply direct_fd.
  Qed.

  Context {R : Type}.
  Variable denotes : R -> option H -> Prop.
  Variable owns : H -> O -> iProp Σ.
  Variable test : H -> iProp Σ.

  (* A strong reference supports a pointer test and one scoped use as
     an argument. The returned live argument restores ownership. *)
  Definition use_owned : iProp Σ :=
    (□ ∀ h x, owns h x -∗ test h ∗ live h (Some x) ∗
      (live h (Some x) -∗ owns h x))%I.

  Definition echo_post p f w (out : status) : iProp Σ :=
    (live p (Some f) ∗ ∃ after, ⌜echo model f w out after⌝ ∗ runtime after (pending_error out))%I.

  (* The client can branch on the returned handle, write on success,
     then release the line even when writing raised an exception. *)
  Lemma run_echo get write drop p f zero raw w :
    integer zero 0 -> integer raw 1 ->
    line_spec (owned_binding denotes owns get) -∗ object_spec write -∗
    release_spec runtime denotes owns (release model) drop -∗
    use_owned -∗ live p (Some f) -∗ runtime w None -∗
    run get (p,zero) (λ v,
      (⌜denotes v None⌝ ∗ ∃ e, echo_post p f w (Raised e)) ∨
      (∃ h, ⌜denotes v (Some h)⌝ ∗ test h ∗
        run write (h,p,raw) (λ out, run drop v (λ _, echo_post p f w out))))%I.
  Proof.
    iIntros (Hzero Hraw) "#Hget #Hwrite #Hdrop #Huse Hp Hw".
    iPoseProof ("Hget" $! (p,zero) (Some f,0) w with "[Hp] Hw") as "Hread"; first by iFrame.
    iApply (run_wand get with "Hread"). iIntros (v) "H".
    iDestruct "H" as (line) "[Href H]".
    iDestruct "H" as (mid Hread) "([Hp _] & Hw)".
    destruct line as [x|e].
    - iRight. iDestruct "Href" as (h Hptr) "Howned".
      iDestruct ("Huse" with "Howned") as "(Htest & Hx & Hback)".
      iExists h. iFrame "Htest". iSplit; first done.
      iPoseProof ("Hwrite" $! (h,p,raw) (Some x,Some f,1) mid with "[Hx Hp] Hw")
        as "Hcall"; first by iFrame.
      iApply (run_wand with "Hcall"). iIntros (out) "H".
      iDestruct "H" as (written Hwrite) "((Hx & Hp & _) & Hw)".
      iDestruct ("Hback" with "Hx") as "Howned".
      iPoseProof ("Hdrop" $! v (Some x) written (pending_error out) with "[Howned] Hw")
        as "Hcall"; first (iExists h; by iFrame).
      iApply (run_wand with "Hcall"). iIntros (ignored) "H".
      iDestruct "H" as (after Hrelease) "Hw". iFrame "Hp". iExists after. iFrame.
      iPureIntro. exists (Returned x), mid. split; [assumption|]. by exists written.
    - iLeft. iFrame "Href". iExists e. iFrame "Hp". iExists mid. iFrame.
      iPureIntro. by exists (Raised e), mid.
  Qed.
End FileObjects.
