From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import Thread GCNewFrame GCNew GCLinks GCTrackFrame GCAllocCode
  GCAllocRaw GCMalloc.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record allocator_env := AllocatorEnv {
  report_no_memory : loc;
  link_gc : loc;
  malloc_type : loc;
  object_malloc : loc;
}.

Definition allocator_body a c :=
  impl_gc_alloc (report_no_memory a) (link_gc a) (malloc_type a) (get_thread c).

Record allocator_frame := AllocatorFrame {
  alloc_type : loc;
  alloc_basic : loc;
  alloc_prefix : loc;
  alloc_size : loc;
  alloc_result : loc;
  alloc_thread : loc;
  alloc_mem : loc;
}.

Definition allocator_blocks a c f :=
  subst_stmt [("tp", val_of_loc (alloc_type f)); ("basicsize", val_of_loc (alloc_basic f));
    ("presize", val_of_loc (alloc_prefix f)); ("size", val_of_loc (alloc_size f));
    ("op", val_of_loc (alloc_result f)); ("tstate", val_of_loc (alloc_thread f));
    ("mem", val_of_loc (alloc_mem f))] <$> f_code (allocator_body a c).

Ltac allocator_jump :=
  iApply wps_goto;
    [rewrite /allocator_blocks lookup_fmap /allocator_body; cbn [impl_gc_alloc f_code];
     repeat (rewrite lookup_insert_ne; last by discriminate); rewrite lookup_insert; done
    |iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Allocator.
  Context `{!refinedcG Σ}.
  Implicit Types (R : loc -> iProp Σ) (F : iProp Σ).

  Definition allocator_entries a c g : iProp Σ :=
    (fntbl_entry (allocate_gc g) (allocator_body a c) ∗
     fntbl_entry (malloc_type a) (impl__PyObject_MallocWithType (object_malloc a)) ∗
     fntbl_entry (get_thread c) (impl__PyThreadState_GET (thread_tls c)))%I.

  Definition allocator_result R F (v : val) : iProp Σ :=
    ((⌜v = val_of_loc NULL_loc⌝ ∗ F) ∨ ∃ p, ⌜v = val_of_loc p⌝ ∗ raw_block R p)%I.

  Definition allocator_post f (Φ : val -> iProp Σ) v : iProp Σ :=
    (alloc_type f ↦|void*| ∗ alloc_basic f ↦|it_layout u64| ∗
     alloc_prefix f ↦|it_layout u64| ∗ alloc_size f ↦|it_layout u64| ∗
     alloc_result f ↦|void*| ∗ alloc_thread f ↦|void*| ∗ alloc_mem f ↦|void*| ∗ Φ v)%I.

  Definition report_failure a c t F : iProp Σ :=
    (thread_cell (thread_tls c) t -∗
      WP call_ptr (report_no_memory a) t {{ v, ⌜v = val_of_loc NULL_loc⌝ ∗ F }})%I.

  (* Only the raw allocator and the two success/error continuations
     are external here. The prefix spaces are consumed and restored
     by the explicit writes in gc_alloc before GC_Link receives them. *)
  Definition malloc_effect a c t R F mem : iProp Σ :=
    ((⌜mem = NULL_loc⌝ ∗ report_failure a c t F) ∨
     ∃ p, ⌜mem = gc_head p⌝ ∗ prefix_space p ∗
       (thread_cell (thread_tls c) t -∗ prefix_space p -∗
        WP call_ptr (link_gc a) p {{ _, raw_block R p }}))%I.

  Definition allocator_service a c t n R F : iProp Σ :=
    if decide (n > max_int i64 - 16) then report_failure a c t F
    else (∀ size, ⌜val_to_Z size u64 = Some (16 + n)%Z⌝ -∗
      WP Call (Val (object_malloc a)) [Val size] {{ malloc_result (malloc_effect a c t R F) }})%I.

  Lemma wp_allocator_frame a c api (tp : loc) u v n (Φ : val -> iProp Σ) :
    val_to_Z u u64 = Some n -> val_to_Z v u64 = Some 16 ->
    fntbl_entry api (allocator_body a c) -∗
    (∀ f, ⌜has_layout_loc (alloc_type f) void*⌝ -∗ alloc_type f ↦ val_of_loc tp -∗
       word_slot (alloc_basic f) u n -∗ word_slot (alloc_prefix f) v 16 -∗
       alloc_size f ↦|it_layout u64| -∗ alloc_result f ↦|void*| -∗
       alloc_thread f ↦|void*| -∗ alloc_mem f ↦|void*| -∗
       WPs Goto "#0" {{ allocator_blocks a c f, allocator_post f Φ }}) -∗
    WP Call (Val api) [Val tp;Val u;Val v] {{ Φ }}.
  Proof.
    iIntros (Hu Hv) "Hapi Hnext".
    have Hlen := val_to_Z_length _ _ _ Hu. have Hlen' := val_to_Z_length _ _ _ Hv.
    iApply (wp_call (val_of_loc api) [val_of_loc tp;u;v] with "Hapi").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|]. do 2 (constructor; first done). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen''.
      destruct locals as [|s [|p [|t [|m [|? ?]]]]]; try discriminate.
      inversion Hlayout as [|x ? l1 ? Hx H1]; subst.
      inversion H1 as [|b ? l2 ? Hb H2]; subst.
      inversion H2 as [|k ? l3 ? Hk H3]; subst. inversion H3; subst. simpl.
      iDestruct "Hargs" as "(Hx & Hb & Hk & _)".
      iDestruct "Hlocals" as "(Hs & Hp & Ht & Hm & _)".
      set f := AllocatorFrame x b k s p t m. iExists (allocator_post f Φ). iSplitL.
      + by iApply ("Hnext" $! f with "[] Hx [$Hb] [$Hk] Hs Hp Ht Hm").
      + iIntros (r) "(Hx & Hb & Hk & Hs & Hp & Ht & Hm & Hpost)". by iFrame.
  Qed.
End Allocator.
