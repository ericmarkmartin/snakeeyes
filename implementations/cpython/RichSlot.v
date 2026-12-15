From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls Methods MethodComparison.
From SnakeEyes.CAPI Require Import Stack Reference Exception.
From SnakeEyes.CPython Require Import Thread MethodDispatch IterSearchCalls
  RichModel RichInvoke RichSlotCode RichSlotFrame RichSlotModel RichSlotLookup RichSlotCall.

Local Open Scope string_scope.

Section Slot.
  Context {W S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable methods : method_model W Id S E.
  Variable protocol : comparison_protocol W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable target_owned : loc -> method_target Id -> iProp Σ.
  Variable env : rich_slot_symbols.
  Variable identifier : comparison -> loc.
  Variable vector t : loc.

  Local Notation action := (rs_action methods protocol).
  Local Notation ready := (rs_ready methods).
  Local Notation missing := (rs_missing protocol).

  Definition rs_lookup_support : iProp Σ :=
    (thread_get runtime (rs_get env) t ∗ rs_names_access runtime env identifier ∗
      rs_lookup_calls methods runtime receiver target_owned env identifier ∗
      rs_target_live runtime target_owned)%I.

  Definition rs_clear_support : iProp Σ :=
    (clear_spec runtime (clear_lookup_error protocol) (rs_clear env) ∗
      rs_decline protocol runtime owned env)%I.

  Definition rs_call_support : iProp Σ :=
    (fntbl_entry (rs_unbound env) (impl_vectorcall_unbound vector) ∗
      rs_vector_spec methods runtime receiver owned target_owned vector t ∗
      drop_target_spec methods runtime target_owned (rs_drop env))%I.

  Definition rs_postcondition op p q x y w v : iProp Σ :=
    (receiver p x ∗ receiver q y ∗ object_post runtime owned (action op x y w) v)%I.

  Definition rs_slot_spec api : iProp Σ :=
    (□ ∀ p q i op x y w, ⌜val_to_Z i i32 = Some (comparison_code op)⌝ -∗
      receiver p x -∗ receiver q y -∗ runtime w None -∗
      WP Call (Val api) [Val p; Val q; Val i] {{ rs_postcondition op p q x y w }})%I.

  Lemma rs_resume op p q x y w result mid v :
    lookup_step methods (comparison_name op) x w result mid ->
    receiver p x -∗ receiver q y -∗
    object_post runtime owned
      ((match result with
        | None => missing x None
        | Some (Raised e) => missing x (Some e)
        | Some (Returned target) => ready y x target
        end) mid) v -∗
    rs_postcondition op p q x y w v.
  Proof.
    iIntros (Hstep) "Hp Hq Hpost". iDestruct "Hpost" as (out after Hrun) "Hnew".
    iFrame "Hp Hq". iExists out, after. iFrame. iPureIntro.
    by eapply (resume_lookup _ _ (ready y) missing _ _ _ _ _ _ Hstep).
  Qed.

  Theorem wp_slot_tp_richcompare api :
    fntbl_entry api (rich_slot_body env) -∗
    rs_lookup_support -∗ rs_clear_support -∗ rs_call_support -∗ rs_slot_spec api.
  Proof.
    iIntros "#Hfn (#Hget & #Hnames & #Hlookup & #Hlive) (#Hclear & #Hdecline)
      (#Hunbound & #Hvector & #Hdrop) !>" (p q i op x y w Hi) "Hp Hq Hw".
    iApply (wp_rich_slot_frame _ _ _ _ _ _ _ Hi with "Hfn").
    iIntros (f Hl) "Ha Hb Hc (Hr & Hf & Ht & Hu & Hstack)".
    have [Ha [Hb _]] := Hl.
    rich_slot_jump. iApply (wps_get_thread with "Hget Hw Ht").
    iIntros (Ht) "Ht Hw". wps_bind.
    iApply (wp_rs_lookup methods runtime receiver target_owned env identifier f p i x op w _ Hl Hi with
      "Hnames Hlookup Ha Hc Hu Hp Hw").
    iIntros (v) "Ha Hc Hpost". iDestruct "Hpost" as (result mid Hstep) "(Hvalue & Hp & Hw)".
    destruct result as [[target|e]|].
    { iDestruct "Hvalue" as (fn -> Htarget _) "[Hu Htarget]".
      iDestruct ("Hlive" with "Htarget Hw") as "#Hbounds".
      iDestruct (loc_in_bounds_ptr_in_range with "Hbounds") as %[Hnz _].
      change (1 ≤ fn.2)%Z in Hnz.
      iApply (wps_store_present with "Hbounds Hf"); [apply val_to_of_loc|lia|].
      iIntros "Hf". iApply (wps_rs_ready methods runtime receiver owned target_owned env f vector t fn target
        p q x y mid _ Hl Htarget with
        "Hunbound Hvector Hdrop Ha Hb Hc Ht Hf Hu Hr Hstack Hp Hq Htarget Hw").
      iIntros (v) "Hp Hq Hout". by iApply (rs_resume _ _ _ _ _ _ _ _ _ Hstep with "Hp Hq Hout"). }
    all: iDestruct "Hvalue" as "[-> Hu]".
    all: iApply (wps_store_absent with "Hf"); first apply val_to_of_loc.
    all: iIntros "Hf".
    all: iApply (wps_rs_missing protocol runtime owned env f x _ _ _ with "Hclear Hdecline Hw").
    all: iIntros "Hout"; iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha";
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb";
      iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht"; iFrame "Ha Hb Hc Hr Ht Hf Hu Hstack".
    all: by iApply (rs_resume _ _ _ _ _ _ _ _ _ Hstep with "Hp Hq Hout").
  Qed.

  Lemma rs_callbacks class subclass installed slot :
    rs_slot_spec (fn_loc slot) -∗
    rd_callbacks (rs_slots methods protocol class subclass installed slot) runtime receiver owned.
  Proof.
    iIntros "#Hslot !>" (fn p q i op x y w Hlookup Hi) "Hp Hq Hw".
    rewrite /rd_lookup /= in Hlookup.
    destruct (installed w (class w x)); [injection Hlookup as <-|done].
    by iApply ("Hslot" $! p q i op x y w with "[] Hp Hq Hw").
  Qed.
End Slot.
