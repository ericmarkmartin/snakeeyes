From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Indexed ParseArgs PathConversion ParseUnits ParseConverters.
From SnakeEyes.Iris Require Import Contract ParseUnits ParseConverters.
From SnakeEyes.CAPI Require Import Forward AsciiConversion PathConversion ParseUnits ParseConverters.
From SnakeEyes.Examples.ParseConverters Require Import Code.
Local Open Scope string_scope.

Section Forward.
  Context `{!refinedcG Σ} {W O A Y E S : Type}.
  Variable model : unit_model W O A Y E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable slot : A -> destination S -> cell_state Y -> iProp Σ.
  Local Notation parse := (tuple_api model runtime receiver slot converter_args).

  Lemma wp_convert client api :
    fntbl_entry client (impl_client_convert api) -∗ parse 1 api -∗ parse 1 client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h f ds t us n fmt w Hok) "Hh Hf Hd Hw".
    iPoseProof ("Hapi" $! h f ds t us n fmt w with "[//] Hh Hf Hd Hw") as "H".
    destruct Hok as [_ [_ Hargs]]. destruct ds as [|d [|? ds]]; try done.
    iApply (wp_forward [("args",PtrOp);("fmt",PtrOp);("convert",PtrOp);("out",PtrOp)]
      client api [val_of_loc h;val_of_loc f.1;val_of_loc d.1.1;val_of_loc d.1.2]
      with "Hfn H"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_convert_pair client api :
    fntbl_entry client (impl_client_convert_pair api) -∗ parse 2 api -∗ parse 2 client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h f ds t us n fmt w Hok) "Hh Hf Hd Hw".
    iPoseProof ("Hapi" $! h f ds t us n fmt w with "[//] Hh Hf Hd Hw") as "H".
    destruct Hok as [_ [_ Hargs]]. destruct ds as [|d [|e [|? ds]]]; try done.
    iApply (wp_forward [("args",PtrOp);("fmt",PtrOp);("first",PtrOp);("p",PtrOp);
        ("second",PtrOp);("q",PtrOp)] client api [val_of_loc h;val_of_loc f.1;
        val_of_loc d.1.1;val_of_loc d.1.2;val_of_loc e.1.1;val_of_loc e.1.2]
      with "Hfn H"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_convert_triple client api :
    fntbl_entry client (impl_client_convert_triple api) -∗ parse 3 api -∗ parse 3 client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h f ds t us n fmt w Hok) "Hh Hf Hd Hw".
    iPoseProof ("Hapi" $! h f ds t us n fmt w with "[//] Hh Hf Hd Hw") as "H".
    destruct Hok as [_ [_ Hargs]]. destruct ds as [|d [|e [|g [|? ds]]]]; try done.
    iApply (wp_forward [("args",PtrOp);("fmt",PtrOp);("first",PtrOp);("p",PtrOp);
        ("second",PtrOp);("q",PtrOp);("third",PtrOp);("r",PtrOp)] client api
        [val_of_loc h;val_of_loc f.1;val_of_loc d.1.1;val_of_loc d.1.2;
         val_of_loc e.1.1;val_of_loc e.1.2;val_of_loc g.1.1;val_of_loc g.1.2]
      with "Hfn H"); [check_forwarder|check_arguments].
  Qed.
End Forward.

Section Paths.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable args : parser W O E.
  Variable paths : path_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation parse := (parse_paths args paths runtime receiver owned 2).
  Local Notation converter := (converter_api paths runtime receiver owned).
  Local Notation slot := (path_slot paths runtime (path_input receiver) NULL_loc
    saved (strong owned) cleared converter_binding).

  Lemma wp_rollback client api h f a p old b q prev t x y bytes more fmt w :
    contents (arrays args) TuplePayload w t = Some [x;y] -> two fmt ->
    view paths w x = Some (BytesPath,bytes) -> ~ List.In 0 bytes ->
    view paths w y = Some (TextPath,more) -> List.In 0 more ->
    fntbl_entry client (impl_client_convert_pair api) -∗ parse api -∗
    path_input receiver h t -∗ name f fmt -∗ converter BytesPath a -∗ saved p old -∗
    converter TextPath b -∗ saved q prev -∗ runtime w None -∗
    WP unit_call converter_args client (h,f,[(a,p,old);(b,q,prev)]) {{ v,
      ⌜val_to_Z v i32 = Some 0⌝ ∗ path_input receiver h t ∗ name f fmt ∗
      cleared p ∗ saved q prev ∗ ∃ e failed after,
        ⌜(∃ raised, fail paths (EmbeddedNUL TextPath) None w e raised ∧
                    release paths y (Some e) raised failed) ∧
         release paths x (Some e) failed after⌝ ∗
        runtime after (Some e) }}.
  Proof.
    iIntros (Ht Hfmt Hx Hbytes Hy Hnul) "Hfn Hapi Hh Hf Ha Hp Hb Hq Hw".
    iPoseProof (wp_convert_pair (path_units args paths) runtime (path_input receiver)
      slot client api with "Hfn Hapi") as "Hclient".
    iApply (wp_later_failure args paths runtime receiver owned client h f a p old b q prev
      t x y BytesPath TextPath bytes fmt w
      (λ e failed, ∃ raised, fail paths (EmbeddedNUL TextPath) None w e raised ∧
                              release paths y (Some e) raised failed) Ht Hfmt Hx Hbytes
      with "Hclient Hh Hf Ha Hp Hb Hq Hw").
    intros out mid Hconv. destruct (embedded_nul _ _ _ _ _ _ _ Hy Hnul Hconv)
      as (e & raised & -> & Hfail & Hdrop).
    exists e. split; first done. by exists raised.
  Qed.

  Lemma wp_two_paths client api h f a p old b q prev t x y bytes text fmt w :
    contents (arrays args) TuplePayload w t = Some [x;y] -> two fmt ->
    view paths w x = Some (BytesPath,bytes) -> ~ List.In 0 bytes ->
    view paths w y = Some (TextPath,text) -> ~ List.In 0 text ->
    fntbl_entry client (impl_client_convert_pair api) -∗ parse api -∗
    path_input receiver h t -∗ name f fmt -∗ converter BytesPath a -∗ saved p old -∗
    converter TextPath b -∗ saved q prev -∗ runtime w None -∗
    WP unit_call converter_args client (h,f,[(a,p,old);(b,q,prev)]) {{ v,
      ⌜val_to_Z v i32 = Some 1⌝ ∗ path_input receiver h t ∗ name f fmt ∗
      strong owned p x ∗ strong owned q y ∗ runtime w None }}.
  Proof.
    iIntros (Ht Hfmt Hx Hbytes Hy Htext) "Hfn Hapi Hh Hf Ha Hp Hb Hq Hw".
    iPoseProof (wp_convert_pair (path_units args paths) runtime (path_input receiver)
      slot client api with "Hfn Hapi") as "Hclient".
    iApply (wp_pair_values args paths runtime receiver owned client h f a p old b q prev
      t x y BytesPath TextPath bytes text fmt w Ht Hfmt Hx Hbytes Hy Htext
      with "Hclient Hh Hf Ha Hp Hb Hq Hw").
  Qed.
End Paths.
