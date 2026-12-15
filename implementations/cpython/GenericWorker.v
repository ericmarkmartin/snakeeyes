From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ObjectInit.
From SnakeEyes.CAPI Require Import Indexed Stack ObjectInit.
From SnakeEyes.CPython Require Import SequenceCheck GCType GCPreHeader InitFrame GenericCode.

Local Open Scope string_scope.

Record generic_env := GenericEnv {
  generic_init : init_env;
  generic_test : loc;
  generic_feature : loc;
  generic_link : loc;
  generic_malloc : loc;
  generic_size : loc;
  generic_prefix : loc;
  inline_size : loc;
  init_inline : loc;
  zero_memory : loc
}.

Definition worker_body d :=
  let a := generic_init d in
  impl__PyType_AllocNoTrack (report_oom a) (generic_feature d) (inline_size d) (generic_link d)
    (init_fixed a) (init_inline d) (init_variable a) (generic_malloc d) (generic_size d)
    (generic_prefix d) (zero_memory d).

Record worker_frame := WorkerFrame {
  arg_type : loc;
  arg_items : loc;
  var_size : loc;
  var_alloc : loc;
  var_obj : loc;
  var_prefix : loc
}.

Definition worker_blocks d f :=
  subst_stmt [("type", val_of_loc (arg_type f)); ("nitems", val_of_loc (arg_items f));
    ("size", val_of_loc (var_size f)); ("alloc", val_of_loc (var_alloc f));
    ("obj", val_of_loc (var_obj f)); ("presize", val_of_loc (var_prefix f))] <$>
    f_code (worker_body d).

Definition plain_flags flags :=
  feature flags 16384 = false ∧ feature flags 24 = false ∧ feature flags 4 = false.

Definition unprefixed l := preheader l = 0 ∧ inline_bytes l = 0.

Lemma plain_prefix flags : plain_flags flags -> preheader_size flags = 0.
Proof. intros (Hgc & Hpre & _). by rewrite /preheader_size Hgc Hpre. Qed.

Lemma plain_total l n : unprefixed l -> ObjectInit.total c_target l n = body c_target l n.
Proof. intros [Hp Hi]. rewrite /ObjectInit.total Hp Hi. lia. Qed.

Lemma plain_generic l n :
  generic_fits c_target l n -> unprefixed l -> plain_fits c_target l (shape l n).
Proof.
  intros Hfits [Hp Hi]. destruct (generic_capacity _ _ _ Hfits) as (_ & He & Hb & Ht).
  destruct Hfits as [Hv [[Hn _] _]]. split; first done. split; first done. split; first done.
  destruct Hv as (_ & _ & Hitem & _). rewrite /extent in He. rewrite /shape.
  destruct (itemsize l =? 0)%Z eqn:Hsize.
  - apply Z.eqb_eq in Hsize. split; [done|nia].
  - apply Z.eqb_neq in Hsize. split; [lia|]. split; [done|]. rewrite /extent. nia.
Qed.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition worker_input f h i : iProp Σ :=
    (⌜has_layout_loc (arg_type f) void* ∧ has_layout_loc (arg_items f) (it_layout i64)⌝ ∗
      arg_type f ↦ val_of_loc h ∗ arg_items f ↦ i)%I.

  Definition worker_lengths f bytes prefix : iProp Σ :=
    (∃ v u, ⌜has_layout_loc (var_size f) (it_layout u64) ∧ val_to_Z v u64 = Some bytes ∧
              has_layout_loc (var_prefix f) (it_layout u64) ∧ val_to_Z u u64 = Some prefix⌝ ∗
       var_size f ↦ v ∗ var_prefix f ↦ u)%I.

  Definition worker_post f (Φ : val -> iProp Σ) r : iProp Σ :=
    (arg_type f ↦|void*| ∗ arg_items f ↦|it_layout i64| ∗ var_size f ↦|it_layout u64| ∗
     var_alloc f ↦|void*| ∗ var_obj f ↦|void*| ∗ var_prefix f ↦|it_layout u64| ∗ Φ r)%I.

  Lemma wp_worker_frame d api h i n Φ :
    val_to_Z i i64 = Some n -> fntbl_entry api (worker_body d) -∗
    (∀ f, worker_input f h i -∗ var_size f ↦|it_layout u64| -∗ var_prefix f ↦|it_layout u64| -∗
      var_alloc f ↦|void*| -∗ var_obj f ↦|void*| -∗
      WPs Goto "#0" {{ worker_blocks d f, worker_post f Φ }}) -∗
    WP call_index api h i {{ Φ }}.
  Proof.
    iIntros (Hi) "Hfn Hnext".
    iApply (wp_call (val_of_loc api) [val_of_loc h; i] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; [exact (val_to_Z_length _ _ _ Hi)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|s [|p [|o [|k [|? ?]]]]]; try discriminate. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)". iDestruct "Hlocals" as "(Hs & Hp & Ho & Hk & _)".
      set f := WorkerFrame a b s p o k.
      iExists (worker_post f Φ). iSplitL.
      + iApply ("Hnext" $! f with "[$Ha $Hb] Hs Hk Hp Ho"). done.
      + iIntros (v) "(Ha & Hb & Hs & Hp & Ho & Hk & Hv)". by iFrame.
  Qed.

  Lemma worker_finish f h i n bytes prefix Φ r :
    val_to_Z i i64 = Some n ->
    worker_input f h i -∗ worker_lengths f bytes prefix -∗
    var_alloc f ↦|void*| -∗ var_obj f ↦|void*| -∗ Φ r -∗ worker_post f Φ r.
  Proof.
    iIntros (Hi) "[%Hargs [Ha Hb]] Hlen Hp Ho Hr".
    iDestruct "Hlen" as (v u (Hs & Hv & Hk & Hu)) "[Hs Hk]".
    iPoseProof (forget_pointer _ _ (proj1 Hargs) with "Ha") as "Ha".
    iPoseProof (forget_int _ _ _ _ (proj2 Hargs) Hi with "Hb") as "Hb".
    iPoseProof (forget_int _ _ _ _ Hs Hv with "Hs") as "Hs".
    iPoseProof (forget_int _ _ _ _ Hk Hu with "Hk") as "Hk". by iFrame.
  Qed.
End Frame.

Ltac worker_jump :=
  iApply wps_goto;
    [rewrite /worker_blocks lookup_fmap /worker_body; cbn [impl__PyType_AllocNoTrack f_code];
     repeat (rewrite lookup_insert_ne; last by discriminate); rewrite lookup_insert; done
    |iNext]; rewrite /subst_stmt /subst_l /subst /=.
