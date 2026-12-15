From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result MethodDef CFunctions.
From SnakeEyes.CPython Require Import Increment CountWord CFunctionNewCode CFunctionFrame
  CFunctionStorage CFunctionHeap GCType GCNewFrame GCNew.

Definition function_size c : Z := if c is DefiningClass then 64 else 56.

Lemma function_allocation_sizes :
  (∀ c, c ≠ DefiningClass ->
    function_size c = Z.of_nat (ly_size struct_cfunction)) ∧
  function_size DefiningClass = Z.of_nat (ly_size struct_cmethod).
Proof. split; last done. by intros [] Hc. Qed.

Section Function.
  Context `{!refinedcG Σ} {W O Fn E : Type}.
  Variable m : function_model W O Fn E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable payload : W -> convention -> loc -> iProp Σ.

  (* The allocator supplies writable payload storage. The fresh count,
     its unused high half and the type share come from the initialization
     proof and travel separately to the tracking step. *)
  Definition function_block w c p : iProp Σ :=
    (blank_fields p ∗ class_field c p None ∗ payload w c p)%I.

  Definition before_tracking e w c p : iProp Σ :=
    (low_count p 1 ∗ upper_half p ∗ low_count (allocation_type e c) (max_int u32) ∗
      payload w c p)%I.

  Definition function_allocator e g : iProp Σ :=
    (□ ∀ b c w, ⌜method_check b = Accepted c⌝ -∗ runtime w None -∗
      ∃ flags, let t := allocation_type e c in let n := function_size c in
        ⌜plain_gc_flags flags⌝ ∗ gc_type_data g t flags n ∗
        gc_allocator g t n
          (λ p, function_block w c p ∗ (gc_type_data g t flags n -∗ runtime w None))
          (∃ err after, ⌜allocate m b c w (Raised err) after⌝ ∗
            (gc_type_data g t flags n -∗ runtime after (Some err))))%I.

  Theorem function_gc_new e g :
    gc_new_entries g (gc_new e) -∗ function_allocator e g -∗
    new_storage m runtime (before_tracking e) e.
  Proof.
    iIntros "#Hcode #Hsource !>" (b c w Hcheck) "Hw".
    iDestruct ("Hsource" $! b c w with "[] Hw") as (flags Hplain) "[Hdata Halloc]"; first done.
    have Hsize : function_size c ∈ u64 by destruct c.
    iPoseProof (wp__PyObject_GC_New _ _ _ _ _ _ _ Hplain Hsize with "Hcode Hdata Halloc") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hdata [[-> Herr]|Hsuccess]]".
    - iLeft. iSplit; first done. iDestruct "Herr" as (err after Hfail) "Hrestore".
      iExists err, after. iSplit; first done. by iApply "Hrestore".
    - iRight. iDestruct "Hsuccess" as (p) "(-> & %Hnz & Htype & Hlo & Hhi & Hfields & Hrestore)".
      iDestruct "Hfields" as "(Hblank & Hclass & Hpayload)".
      iDestruct "Hdata" as "(Hflags & Hbasic & Hsat & Htrace)".
      iDestruct (split_saturation with "Hsat") as "[Hsat Hshare]".
      iDestruct ("Hrestore" with "[$Hflags $Hbasic $Hsat $Htrace]") as "Hw".
      iExists p. by iFrame.
  Qed.
End Function.
