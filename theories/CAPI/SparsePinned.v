From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Truth Text Indexed BufferAccess BufferExports
  ParseArgs ParseKeywords ParseUnits ParseSparse ParseGuards ParseScalars ParseStrings ParseViews
  ParseChoice ParsePinned SparsePinned.
From SnakeEyes.Iris Require Import Contract BufferAccess ParseUnits ParseChoice ParseSparse.
From SnakeEyes.CAPI Require Import Reference AsciiConversion BufferAccess ParseArgs ParseKeywords
  ParseUnits ParseProfile ParseChoice ParsePinned ParseTail ParseSparse.
Require SnakeEyes.CAPI.ParseGuards SnakeEyes.CAPI.ParseScalars SnakeEyes.CAPI.ParseViews
        SnakeEyes.CAPI.VaList.
Local Open Scope list_scope.

Definition abi := combine ParsePinned.abi guards.
Definition tail := ParseTail.join (ParseTail.join view_types scalar_types) guard_types.
Definition kinds checked :=
  [inl (inl ParseViews.Descriptor);inr (checked : bool);inl (inr ParseScalars.IntOut)].
Definition destinations p cls q old n prev :=
  [inl (inl (TextBuffer,p));inr (cls,q,old);inl (inr (Predicate,n,prev))]
    : list (format * loc + ParseScalars.output + ParseGuards.output).
Definition actual (p : loc) (cls : option loc) q n :=
  match cls with None => [p;q;n] | Some t => [p;t;q;n] end.

Lemma cursor_exact p cls q old n prev :
  flat_map (cursor_args tail) (destinations p cls q old n prev) =
    [VaList.Ptr VaList.Buffer p] ++
    (match cls with None => [] | Some t => [VaList.Ptr VaList.TypeObject t] end) ++
    [VaList.Ptr VaList.ObjectOut q; VaList.Ptr (VaList.IntOut i32) n].
Proof. by destruct cls. Qed.

Section Pinned.
  Context `{!refinedcG Σ} {W O B K T E : Type}.
  Variable kw : keyword_model W O E.
  Variable vm : view_model W O B K T E.
  Variable sm : scalar_model W O E.
  Variable gm : guard_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned type_ref : loc -> O -> iProp Σ.
  Variable address : O -> loc.
  Variable start : B -> loc.
  Variable auxiliary : loc -> issued T O B -> iProp Σ.
  Variable ticket : T -> export_view O B -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable object_address : W -> O -> loc.
  Local Notation handle := (λ h t, live_argument receiver h (Some t)).
  Local Notation allow := (λ _ _ _, True).
  Local Notation view_cell := (ParseViews.slot owned address start auxiliary ticket).

  Definition model :=
    Runtime.ParseChoice.choice
      (Runtime.ParseChoice.choice (buffers vm) (Runtime.ParseScalars.scalars sm))
      (guarded gm).
  Definition cells := mixed_slot (ParsePinned.slot owned address start auxiliary ticket)
    (ParseGuards.guard_slot type_ref live object_address).
  Definition direct checked :=
    direct_api abi kw model allow runtime receiver cells (kinds checked).
  Definition via project checked :=
    list_api abi tail kw model allow runtime receiver cells project (kinds checked).

  Definition response (a : cell_state (view T O B)) (b : cell_state Z) (out : api_result unit E) :=
    Answer [map_cell (λ x, inl (inl x)) a; Unchanged; map_cell (λ x, inl (inr x)) b] out
      : answer (view T O B + Z + W * O) E.

  Definition post h k f ns p cls q old n prev g t d x (dup : option O) z fmt w (v : val) :=
    (handle h t ∗ handle k d ∗ name f fmt ∗ keyword_names ns sparse_names ∗
     ParseGuards.target type_ref g cls ∗ cell q old ∗
     ∃ fault a b out after,
       ⌜ParseKeywords.permitted kw w fault ∧
         transaction kw vm sm x z w (path_for dup fault) (response a b out) after ∧
         val_to_Z v i32 = Some (encode_result (λ _,1) 0 out).1⌝ ∗
       view_cell TextBuffer (TextBuffer,p) a ∗
       ParseScalars.scalar_slot Predicate (Predicate,n,prev) b ∗ runtime after (pending out))%I.

  (* Both O and O! can be omitted. Retain the type handle and the
     untouched pointer word even when the following scalar is written
     and the entire parse subsequently fails. *)
  Theorem wp_sparse api h k f ns p cls q old n prev g t d x dup z fmt w :
    Indexed.contents (arrays (parser_ops kw)) TuplePayload w t = Some [x] ->
    dictionary kw w d = Some (SparsePinned.supplied dup z) ->
    stable_lookup kw w d ->
    matches_body (ParseSparse.body model limits (fields g)) fmt ->
    route vm TextBuffer x w = Request false ->
    direct (present cls) api -∗ handle h t -∗ handle k d -∗ name f fmt -∗
    keyword_names ns sparse_names -∗ view_space p -∗ ParseGuards.target type_ref g cls -∗
    cell q old -∗ ParseScalars.saved i32 n prev -∗ runtime w None -∗
    WP keyword_call ParseArgs.supplied api (h,k,f,ns,tt,actual p cls q n)
      {{ post h k f ns p cls q old n prev g t d x dup z fmt w }}.
  Proof.
    iIntros (Ht Hd Hstable Hfmt Hr) "Hapi Hh Hk Hf Hns Hp Hcls Hq Hn Hw".
    have Hok : ParseSparse.profile kw model allow (length (kinds (present cls))) limits (fields g)
        (destinations p cls q old n prev) fmt sparse_names (Some t) (Some d) w.
    { split; last done. split; [|split; [done|apply ParseSparse.unrestricted]].
      split; first done. split; first by simpl; lia. split; [apply names_valid|done]. }
    have Hargs : actual p cls q n = flat_map (spread abi) (destinations p cls q old n prev)
      by destruct cls.
    iPoseProof (wp_parse abi kw model allow runtime receiver cells (kinds (present cls))
      api h k f ns (destinations p cls q old n prev) limits (fields g) fmt sparse_names
      (Some t) (Some d) w Hok eq_refl with "Hapi Hh Hk Hf Hns [Hp Hcls Hq Hn] Hw")
      as "H"; first by iFrame.
    rewrite Hargs. iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & $ & H)".
    iDestruct "H" as (r after [Hv Hrun]) "[Hslots Hw]".
    apply (SparsePinned.parsed kw vm sm gm g t d x dup z w r after Ht Hd Hr)
      in Hrun as (fault & Hf & Htx).
    inversion Htx as [path e end' Hget | skip i mid e failed end' Hget Hraise Hdrop |
      last i mid e failed end' Hget Htest Hdrop | why i mid b ready e failed end' Hget Htest Hraise Hdrop |
      i mid b end' Hget Htest]; subst;
      iDestruct "Hslots" as "(Hp & [Hcls Hq] & Hn & _)"; iFrame "Hcls Hq".
    - iExists fault,Refused,Unchanged,(Raised e),after. by iFrame.
    - iExists fault,(Disposed (Exported i)),Unchanged,(Raised e),after. by iFrame.
    - iExists fault,(Disposed (Exported i)),Refused,(Raised e),after. by iFrame.
    - iExists fault,(Disposed (Exported i)),(Stored (truth_int IsTrue b)),(Raised e),after. by iFrame.
    - iExists fault,(Stored (Exported i)),(Stored (truth_int IsTrue b)),(Returned tt),after. by iFrame.
  Qed.
End Pinned.
