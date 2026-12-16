From caesium Require Import notation.
From SnakeEyes.Palladium Require Import Language Lockstep ForcedSteps.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns NativeRead NativeStart NativeCells
  NativeBlocks NativePair NativeReturn NativeHistory NativeResume NativeCapacity.
From SnakeEyes.Examples.Fields Require Import Code.
From SnakeEyes.Examples.CFunctions Require Import CallbackInstructions NullaryForward
  HelperMachine HelperSlots.

(* A setter forwards two pointers and discards the void result.
   The caller chooses the pointer values. A cleared field uses NULL. *)
Definition forwards_setter (fn : function) api :=
  pair_layout fn ∧ fn.(f_local_vars) = [] ∧
  ∀ a b, (pair_frame fn a b).(rf_fn).(f_code) !! fn.(f_init) =
    Some (ExprS (Call (Val (fn_loc api)) [parameter_load a;parameter_load b]) (Return (Val VOID))).

Lemma set_context_forwards api :
  forwards_setter (impl_client_set_context (fn_loc api)) api.
Proof.
  split; first done. split; first done. intros a b.
  cbn [pair_frame entered_frame rf_fn install subst_function f_code].
  rewrite lookup_fmap. reflexivity.
Qed.

Lemma first_slot fn x y σ a b hs :
  pair_layout fn -> pair_storage fn x y σ a b hs ->
  has_layout_loc a (ot_layout PtrOp) ∧ stack_bytes a (val_of_loc x) 0 hs.(hs_heap).
Proof.
  intros Hlayout [Hl H]. unfold pair_layout in Hlayout. rewrite Hlayout in Hl.
  split; first by inversion Hl.
  inversion H as [|? m ? ? ? ? ? ? Ha Hrest]; subst.
  inversion Hrest as [|? u ? ? ? ? ? ? Hb Hend]; subst.
  inversion Hend; subst.
  inversion Ha as [? ? i ? ? al1 Hloc Hnew Hin Hfree]; subst.
  inversion Hb as [? ? j ? ? al2 Kloc Knew Kin Kfree]; subst.
  by apply bytes_preserved.
Qed.

Lemma pair_arguments fn x y σ ls hs :
  pair_layout fn -> arguments fn (pair_values x y) σ ls hs ->
  ∃ a b, ls = [a;b].
Proof.
  intros Hlayout [Hl _]. have Heq := Forall2_length _ _ _ Hl.
  unfold pair_layout in Hlayout. rewrite Hlayout in Heq.
  destruct ls as [|a [|b [|c ls]]]; try discriminate. by exists a,b.
Qed.

Lemma pair_preserved fn x y σ τ :
  pair_layout fn -> helper_change fn (pair_values x y) σ τ -> preserved σ τ.
Proof.
  intros Hl (ls & hs & H & Hfree). destruct (pair_arguments _ _ _ _ _ _ Hl H) as (a & b & ->).
  exact (returned_pair _ _ _ _ _ _ _ _ _ Hl H (preserved_refl _) Hfree).
Qed.

Lemma pair_room fn x y σ :
  pair_layout fn -> capacity σ 1 -> ∃ τ, helper_change fn (pair_values x y) σ τ.
Proof.
  intros Hl Hroom.
  destruct (reserve_capacity fn x y σ 0 Hl Hroom) as (a & b & hs & H & _).
  destruct (release_pair _ _ _ _ _ _ _ Hl H) as (τ & Hfree & _).
  exists τ,[a;b],hs. done.
Qed.

Definition discard_void rf := [StmtCtx (ExprSCtx (Return (Val VOID))) rf].
Definition first_argument (api : addr) b (K : context) :=
  ExprCtx (CallRCtx (val_of_loc (fn_loc api)) [] [read_pointer Na1Ord b]) :: K.
Definition second_argument (api : addr) x (K : context) :=
  ExprCtx (CallRCtx (val_of_loc (fn_loc api)) [val_of_loc x] []) :: K.

Lemma setter_start fn api a b σ :
  forwards_setter fn api ->
  unique_step c_step (entry_code fn [a;b]) σ
    (plug (first_argument api b (discard_void (pair_frame fn a b))) (read_pointer Na1Ord a)) σ.
Proof.
  intros (_ & _ & Hcode). apply c_reduces.
  exact (goto_code (pair_frame fn a b) fn.(f_init)
    (ExprS (Call (Val (fn_loc api)) [parameter_load a;parameter_load b])
      (Return (Val VOID))) σ (Hcode a b)).
Qed.

Lemma first_value api b K x :
  plug (first_argument api b K) (of_val (val_of_loc x)) =
    plug (second_argument api x K) (read_pointer Na1Ord b).
Proof. reflexivity. Qed.

Lemma second_value api x K y :
  plug (second_argument api x K) (of_val (val_of_loc y)) = plug K (invoke_c api (pair_values x y)).
Proof. reflexivity. Qed.

Lemma setter_resume rf σ :
  unique_step c_step (plug (discard_void rf) (of_val VOID)) σ (closing rf VOID) σ.
Proof. apply c_reduces. exact (sequence_code rf VOID (Return (Val VOID)) σ). Qed.

Section Steps.
  Context {W Id : Type}.
  Variable ptr : pointers Id.
  Variable api : addr.
  Variable update : W -> W.
  Variable x y : loc.
  Local Notation encode := (λ _ : unit,VOID).
  Local Notation inspect := (λ _ : W,tt).
  Local Notation args := (pair_values x y).
  Local Notation read := (helper_load ptr api encode inspect update args).

  (* Goto, two loads with two steps each, the import, the ignored
     result, the C return and the final void decoder. *)
  Lemma setter_proof fn σ :
    forwards_setter fn api -> σ.(st_fntbl) !! api = None ->
    slot_proof ptr api encode inspect update args fn σ 9.
  Proof.
    intros Hbody Hapi. have Hl := proj1 Hbody. constructor.
    - unfold pair_layout in Hl. rewrite Hl. repeat constructor.
    - exact (proj1 (proj2 Hbody)).
    - intros ls hs H. destruct (pair_arguments _ _ _ _ _ _ Hl H) as (a & b & ->).
      destruct (release_pair _ _ _ _ _ _ _ Hl H) as (τ & Hfree & _). by exists τ.
    - intros ls hs w err τ H Hfree.
      destruct (pair_arguments _ _ _ _ _ _ Hl H) as (a & b & ->).
      destruct (first_slot _ _ _ _ _ _ _ Hl H) as [Ha Hx].
      destruct (read_second _ _ _ _ _ _ _ Hl H) as [Hb Hy].
      econstructor; first by apply helper_reduces, (setter_start _ _ _ _ _ Hbody).
      eapply (forced_append _ _ _ _ _ _ 6 _ _
        (read x _ _ (entry_state σ hs) _ _ Ha Hx)). rewrite first_value.
      eapply (forced_append _ _ _ _ _ _ 4 _ _
        (read y _ _ (entry_state σ hs) _ _ Hb Hy)). rewrite second_value.
      econstructor; first by apply (helper_service ptr api encode inspect update args _
        w (entry_state σ hs) _ Hapi).
      econstructor; first by apply helper_reduces, setter_resume.
      econstructor; first by apply helper_reduces, helper_end.
      econstructor; first by apply (helper_result ptr api encode inspect update args
        ltac:(by intros [] []) tt).
      constructor.
  Qed.
End Steps.
