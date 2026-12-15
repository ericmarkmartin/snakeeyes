From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BuiltinTable.
From SnakeEyes.Iris Require Import Contract BuiltinTable.
From SnakeEyes.CAPI Require Import Binary CString Binding AsciiConversion.

(* LP64 struct _inittab has one object pointer and one function pointer. *)
Definition capacity := max_int size_t / 16.
Definition status out := match out with Added => 0 | NoSpace => -1 end%Z.
Definition pair_code state :=
  match state with Neither => 1 | FirstOnly => -1 | Both => 0 end%Z.

Section Table.
  Context `{!refinedcG Σ}.
  Context {F : Type}.
  Variable startup : list (builtin F) -> iProp Σ.
  Variable function_of : F -> function.
  Variable valid : loc -> F -> iProp Σ.

  Definition initializer_code p f :=
    (⌜p.2 <> 0⌝ ∗ fntbl_entry p (function_of f) ∗ valid p f)%I.

  Definition append_entry api : binding Σ ((loc * Qp) * loc) outcome :=
    caesium_binding (λ arg, call_pair api arg.1.1 arg.2)
      (λ v out, val_to_Z v i32 = Some (status out)).

  Definition append_api api :=
    append_spec capacity startup name initializer_code (append_entry api).

  Definition completed p q data f g t v : iProp Σ :=
    (∃ state, ⌜val_to_Z v i32 = Some (pair_code state)⌝ ∗
      ⌜select data (paired t (Entry data f) (Entry data g) state) =
        match state with Neither => select data t | FirstOnly => Some f | Both => Some g end⌝ ∗
      pair_post capacity startup name p q data f g t state)%I.

  Lemma name_shares p q data :
    name (p,q) data -∗ name (p,(q/2)%Qp) data ∗ name (p,(q/2)%Qp) data.
  Proof.
    iIntros "H". iDestruct "H" as (bytes Hbytes) "[H1 H2]".
    iSplitL "H1"; iExists bytes; by iFrame.
  Qed.

  Lemma wp_two api p q h k data f g t :
    valid_name data ->
    append_api api -∗ name (p,q) data -∗ □ initializer_code h f -∗
    □ initializer_code k g -∗ startup t -∗
    WP call_pair api p h {{ v, ∃ first, ⌜val_to_Z v i32 = Some (status first)⌝ ∗
      match first with
      | Added => WP call_pair api p k {{ completed (p,(q/2)%Qp) (p,(q/2)%Qp) data f g t }}
      | NoSpace => completed (p,(q/2)%Qp) (p,(q/2)%Qp) data f g t (i2v 1 i32)
      end }}.
  Proof.
    iIntros (Hdata) "Hapi Hp Hf Hg Htable".
    iDestruct (name_shares with "Hp") as "[Hp Hq]".
    iPoseProof (run_pair capacity startup name initializer_code (append_entry api)
      (p,(q/2)%Qp) (p,(q/2)%Qp) h k data f g t Hdata
      with "Hapi Hp Hq Hf Hg Htable") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (first Hz) "H".
    iExists first. iSplit; first done. destruct first.
    - iApply (wp_wand with "H"). iIntros (z) "H". iDestruct "H" as (second Hs) "H".
      iExists (second_result second). iFrame. iSplit; first by destruct second.
      iPureIntro. apply pair_outcome.
    - iExists Neither. by iFrame.
  Qed.
End Table.
