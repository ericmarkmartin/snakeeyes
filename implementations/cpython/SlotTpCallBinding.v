From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods CallFrame.
From SnakeEyes.Iris Require Import Contract ItemCalls.
From SnakeEyes.CAPI Require Import Ternary Reference Binding.
From SnakeEyes.CPython Require Import SlotTpCallFrame SlotTpLookup SlotTpCallApi.

Section Logical.
  Context `{!refinedcG Σ} {W Slot E A : Type} `{Countable Id}.
  Variable methods : method_model W Id Slot E.
  Variable invoke : method_target Id -> A -> effect W Id E.
  Variable missing : Id -> effect W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable target : loc -> method_target Id -> iProp Σ.
  Variable args : loc -> loc -> A -> iProp Σ.
  Variable returns : val -> Prop.
  Variable class : W -> E -> loc.
  Variable e : st_symbols.
  Variable g : required_symbols.
  Variable t : loc.

  Variable ptr : Id -> loc.
  Variable pack : A -> loc * loc.
  Variable hold : Id -> iProp Σ.
  Variable frame : A -> iProp Σ.

  (* Only this projection fixes stable C handles. A frame can retain
     packed argument identities and two equal handles still require
     the separate loans requested by the logical call. *)
  Definition st_binding api : binding Σ (Id * A) (api_result Id E) :=
    caesium_binding
      (λ input : Id * A, call_three api (ptr input.1)
        (val_of_loc (pack input.2).1) (pack input.2).2)
      (λ v out, returns v ∧ pointer_value v
        (match out with Returned y => Some (ptr y) | Raised _ => None end)).

  Definition st_arguments :=
    (□ ∀ x input, hold x -∗ frame input -∗
      receiver (ptr x) x ∗ args (pack input).1 (pack input).2 input ∗
      (receiver (ptr x) x -∗ args (pack input).1 (pack input).2 input -∗
       hold x ∗ frame input))%I.

  Definition st_output :=
    (□ ∀ p y, owned p y -∗ ⌜p = ptr y⌝ ∗ hold y)%I.

  (* This is the same logical specification as implement_framed_method.
     The C proof realizes its own binding. On an exception the runtime
     carries the pending identity and the caller gets both loans back. *)
  Theorem implement_slot_tp_call api ml tls current desc locate :
    returns (val_of_loc NULL_loc) ->
    st_code e g api ml tls current -∗
    st_actions methods invoke missing runtime receiver owned target args returns class e g t
      ml tls desc locate -∗ st_arguments -∗ st_output -∗
    item_call_spec runtime hold frame hold
      (framed_method methods invoke call_name missing) (st_binding api).
  Proof.
    iIntros (Hnull) "#Hcode #Hactions #Hlend #Houtput !>". iIntros (x input w) "Hx Ha Hw".
    iDestruct (st_link with "Hcode Hactions") as "(Hslot & Hthread & Hhooks)".
    iDestruct ("Hlend" with "Hx Ha") as "(Hp & Ha & Hrestore)".
    iPoseProof (wp_slot_method methods invoke missing runtime receiver owned target args returns class
      e g t api (ptr x) x (pack input).1 (pack input).2 input w Hnull
      with "Hslot Hthread Hhooks Hp Ha Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(Hp & Ha & %Hreturn & Hpost)".
    iDestruct ("Hrestore" with "Hp Ha") as "[Hx Ha]".
    iDestruct "Hpost" as (out after Haction) "Hresult".
    iExists out. destruct out as [y|err].
    - iDestruct "Hresult" as "[Href Hw]".
      iDestruct "Href" as (q Hv) "Hnew".
      iDestruct ("Houtput" with "Hnew") as "[-> Hy]".
      iSplit; first done. iExists after. by iFrame.
    - iDestruct "Hresult" as "[%Hv Hw]". iSplit; first done. iExists after. by iFrame.
  Qed.
End Logical.
