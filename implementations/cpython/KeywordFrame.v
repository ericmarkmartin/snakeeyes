From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import BoundVector.

Local Open Scope string_scope.

(* Shared by dispatch from a tuple and dispatch from an existing flat
   array. The new values array and name tuple live until the post-call
   cleanup, regardless of the callback's return value. *)
Record kw_regs := KeywordRegisters {
  kr_thread : loc; kr_function : loc; kr_callable : loc; kr_count : loc;
  kr_values : loc; kr_names : loc; kr_result : loc
}.

Definition kr_layout r :=
  has_layout_loc (kr_thread r) void* ∧ has_layout_loc (kr_function r) void* ∧
  has_layout_loc (kr_callable r) void* ∧ has_layout_loc (kr_count r) (it_layout i64) ∧
  has_layout_loc (kr_values r) void* ∧ has_layout_loc (kr_names r) void* ∧
  has_layout_loc (kr_result r) void*.

(* The tuple path needs just two additional inputs. *)
Definition kw_blocks mt dict r (a k : loc) :=
  subst_stmt [("tstate", val_of_loc (kr_thread r)); ("func", val_of_loc (kr_function r));
    ("callable", val_of_loc (kr_callable r)); ("tuple", val_of_loc a);
    ("kwargs", val_of_loc k); ("args", val_of_loc (kr_values r));
    ("result", val_of_loc (kr_result r)); ("nargs", val_of_loc (kr_count r));
    ("kwnames", val_of_loc (kr_names r))] <$> f_code (bc_vector_body mt dict).

Section Frame.
  Context `{!refinedcG Σ}.

  Definition kr_params r t fn p :=
    (kr_thread r ↦ val_of_loc t ∗ kr_function r ↦ val_of_loc fn ∗
     kr_callable r ↦ val_of_loc p)%I.

  Definition kr_temps r :=
    (kr_values r ↦|void*| ∗ kr_names r ↦|void*| ∗ kr_result r ↦|void*|)%I.

  Definition kr_clear r :=
    (kr_thread r ↦|void*| ∗ kr_function r ↦|void*| ∗ kr_callable r ↦|void*| ∗
     kr_count r ↦|it_layout i64| ∗ kr_temps r)%I.

  Definition kw_post r (a k : loc) (Φ : val -> iProp Σ) ret :=
    (kr_clear r ∗ a ↦|void*| ∗ k ↦|void*| ∗ Φ ret)%I.

  Lemma kr_forget r t fn p v n :
    kr_layout r -> val_to_Z v i64 = Some n ->
    kr_params r t fn p -∗ kr_count r ↦ v -∗ kr_temps r -∗ kr_clear r.
  Proof.
    iIntros ((Ht & Hf & Hp & Hn & _) Hv) "(Ht & Hf & Hp) Hn Htemps".
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    iPoseProof (forget_pointer _ _ Hf with "Hf") as "Hf".
    iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
    iPoseProof (forget_int _ _ _ _ Hn Hv with "Hn") as "Hn". by iFrame.
  Qed.

  Lemma wp_kw_frame mt dict api t fn p a k (Φ : val -> iProp Σ) :
    fntbl_entry api (bc_vector_body mt dict) -∗
    (∀ r c d, ⌜kr_layout r⌝ -∗ ⌜has_layout_loc c void*⌝ -∗ ⌜has_layout_loc d void*⌝ -∗
      kr_params r t fn p -∗ c ↦ val_of_loc a -∗ d ↦ val_of_loc k -∗
      kr_count r ↦|it_layout i64| -∗ kr_temps r -∗
      WPs Goto "#0" {{ kw_blocks mt dict r c d, kw_post r c d Φ }}) -∗
    WP bc_vector_call api t fn p a k {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_call (val_of_loc api)
      [val_of_loc t; val_of_loc fn; val_of_loc p; val_of_loc a; val_of_loc k] with "Hfn").
    - apply val_to_of_loc.
    - do 5 (constructor; first apply val_of_loc_n_length). constructor.
    - iNext. iIntros (params locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|h ? hx ? Ht Hhx]; subst.
      inversion Hhx as [|f ? fx ? Hf Hfx]; subst.
      inversion Hfx as [|b ? bx ? Hp Hbx]; subst.
      inversion Hbx as [|c ? cx ? Ha Hcx]; subst.
      inversion Hcx as [|d ? dx ? Hk Hdx]; subst. inversion Hdx; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|args [|out [|n [|names [|? ?]]]]]; try discriminate.
      iDestruct "Hargs" as "(Ht & Hf & Hp & Ha & Hk & _)".
      iDestruct "Hlocals" as "(Hargs & Hr & Hn & Hnames & _)".
      iDestruct (heap_mapsto_layout_has_layout with "Hargs") as %Hargs.
      iDestruct (heap_mapsto_layout_has_layout with "Hr") as %Hr.
      iDestruct (heap_mapsto_layout_has_layout with "Hn") as %Hn.
      iDestruct (heap_mapsto_layout_has_layout with "Hnames") as %Hnames.
      set r := KeywordRegisters h f b n args names out.
      iExists (kw_post r c d Φ). iSplitL.
      + iApply ("Hbody" $! r c d with "[] [] [] [$Ht $Hf $Hp] Ha Hk Hn [$Hargs $Hnames $Hr]");
          [iPureIntro; by repeat split|done|done].
      + iIntros (v) "((Ht & Hf & Hp & Hn & Hargs & Hnames & Hr) & Ha & Hk & Hpost)".
        simpl. by iFrame.
  Qed.
End Frame.
