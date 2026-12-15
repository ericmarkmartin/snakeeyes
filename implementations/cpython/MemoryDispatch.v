From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import Fields MemoryCode MemoryTable.

Local Open Scope string_scope.

Definition through_allocator rt d op args :=
  Call (use{PtrOp} ((allocator_expr rt d) at{struct_allocator} (op_name op)))%E
    ((use{PtrOp} ((allocator_expr rt d) at{struct_allocator} "ctx"))%E :: args).

Section Dispatch.
  Context `{!refinedcG Σ}.

  Lemma read_allocator_address rt d :
    allocator_bounds rt d -∗ reads_ptr True (allocator_expr rt d) (allocator_address rt d).
  Proof.
    iIntros "(#Hrt & #Hroot & #Hstd & _) !>" (Φ) "_ Hnext".
    rewrite /allocator_expr. wp_bind.
    iApply (wp_get_member _ _ _ struct_runtime "allocators" with "Hrt");
      [apply val_to_of_loc|by eexists|]. iNext. wp_bind.
    iApply (wp_get_member _ _ _ struct__pymem_allocators "standard" with "Hroot");
      [apply val_to_of_loc|by eexists|]. iNext.
    iApply (wp_get_member _ _ _ struct_standard_allocators (domain_name d) with "Hstd");
      [apply val_to_of_loc|by destruct d; eexists|]. iNext. by iApply "Hnext".
  Qed.

  (* These arguments are evaluated after reading the domain callback
     and context pointer. The same rule handles one and two arguments. *)
  Definition remaining_args tbl op (args : list expr) (Φ : val -> iProp Σ) : iProp Σ :=
    (foldr (λ (e : expr) (f : list val -> iProp Σ), (λ vl, WP e {{ v, f (vl ++ [v])%list }}))
      (λ vl, WP Call (Val (mem_callback tbl op)) (Val <$> vl) {{ Φ }})
        args [val_of_loc (mem_context tbl)])%I.

  Lemma wp_through_allocator rt d tbl op args Φ :
    slots rt d tbl op -∗ remaining_args tbl op args Φ -∗
    WP through_allocator rt d op args {{ Φ }}.
  Proof.
    iIntros "(#Hb & Hctx & Hfn) Hargs".
    iPoseProof (read_allocator_address with "Hb") as "#Htable".
    iPoseProof (read_field _ _ _ struct_allocator (op_name op) (mem_callback tbl op)
      ltac:(by destruct op; eexists) with "Htable") as "#Hfunction".
    iPoseProof (read_field _ _ _ struct_allocator "ctx" (mem_context tbl)
      ltac:(by eexists) with "Htable") as "#Hcontext".
    rewrite /through_allocator. iApply wp_call_bind.
    iApply ("Hfunction" with "[$Hfn]"). iIntros "_".
    iApply ("Hcontext" with "[$Hctx]"). iIntros "_". done.
  Qed.
End Dispatch.
