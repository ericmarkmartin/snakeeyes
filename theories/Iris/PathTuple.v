From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects MapResult Text GraphEdit
  ParseArgs ParseUnits ParseConverters ConverterFormat PathConversion PathGraph PathCodec PathTuple.
From SnakeEyes.Iris Require Import Contract Ownership Realization GraphEdit ParseUnits UnitProgram
  PathConversion PathSlot PathCell PathCases ParseConverters ConverterVisits.

Definition dest := (path_kind * gname * option nat)%type.
Definition request := (option nat * text * list dest)%type.
Definition prepare (a : request) w (_ : option nat) :=
  let out := read_args (minimum a.1.2) (length a.2) (default 0 a.1.1) w in
  (map_result (λ xs, Some <$> xs) out,w,pending out).

Section Parse.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat), !ghost_varG Σ (option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation state := (edit_state γ heap η).
  Local Notation hold := (root γ).
  Local Notation callback := (PathCases.convert γ η).

  (* Stronger than the ordinary tuple borrow. Each occurrence of an
     argument supplies a separate loan for the duration of this call.
     No new roots are acquired merely by opening this representation. *)
  Definition items t := ([∗ list] x ∈ children t, hold x)%I.
  Definition receive h x := (argument hold h x ∗ items x)%I.
  Definition name (f bytes : text) : iProp Σ := ⌜f = bytes⌝%I.
  Definition slot := path_slot model state receive None cell (own hold pointer) cleared callback.
  Definition begin := edit_step γ heap η prepare (λ _,None) (λ _,None).
  Definition invoke := tuple_binding (visit_path (O:=nat) callback)
    (undo_path None callback) begin.

  Lemma loans_exact t : items t ⊣⊢ loans receive (Some <$> children t) (children t).
  Proof.
    rewrite /items /loans. have H := member_leaves t.
    induction H as [|x xs Hx _ IH]; first done.
    rewrite /= IH /receive /argument /items Hx big_sepL_nil.
    iSplit; [by iIntros "[$ $]"|by iIntros "([[_ $] _] & $)"].
  Qed.

  Lemma callback_ok kind :
    ⊢ converter_spec model state receive None cell (own hold pointer) cleared kind (callback kind).
  Proof. iApply with_resources. iApply convert_ok. Qed.

  Lemma prepare_ok count : ⊢ start_spec units state receive name count begin.
  Proof.
    iIntros "!>" (h f ds t us n bytes w [Hvalid [_ Hcount]]) "[[-> Ht] Hitems] -> Hw".
    have Hmin := minimum_exact units (λ _,eq_refl) n us bytes Hvalid.
    iApply (run_edit γ heap η prepare (λ _,None) (λ _,None) (Some t,bytes,ds) w None _
      with "Hw []"); [apply SameGraph| |done|done|].
    - change (GraphTransition.available (heap w)
        (pending (read_args (minimum bytes) (length ds) t w))).
      destruct (read_args _ _ _ _) as [xs|e] eqn:H; first done. by eapply error_live.
    - rewrite /prepare. cbn [fst snd default id]. rewrite Hmin Hcount.
      have Hp := prepared_ok n count t w.
      destruct (read_args n count t w) as [xs|e] eqn:H.
      + apply read_ok in H. subst xs. iIntros "Hw _".
        iSplit; first by iPureIntro; reflexivity.
        iExists (children t). iSplit; first by iPureIntro; exact Hp.
        rewrite -loans_exact. iFrame. iIntros "$". iPureIntro. reflexivity.
      + iIntros "Hw _". iSplit; first by iPureIntro; reflexivity.
        iExists w. iSplit; first by iPureIntro; exact Hp. iFrame. iPureIntro. reflexivity.
  Qed.

  Theorem paths_ok count :
    ⊢ paths_spec args model state receive None cell (own hold pointer) cleared callback
      name count invoke.
  Proof. iApply implement_paths. iApply prepare_ok. Qed.

  Theorem available : realizable invoke.
  Proof.
    exact (realize_paths None callback (convert_available γ η) begin
      (realize_edit γ heap η prepare (λ _,None) (λ _,None))).
  Qed.
End Parse.
