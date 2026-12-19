From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Errors.
From SnakeEyes.Iris Require Import Contract Ownership.
From SnakeEyes.CAPI Require Import Binary CString.
From SnakeEyes.CPython Require Import PresenceCode ReleaseCode Thread VectorFields
  Indicator CheckCall RecursionBudget VectorDispatch MakeTpCallFrame MakeTpCallTuple
  MakeTpCallNoArgs MakeTpCallBudget MakeTpCallVector OptionalAttrFrame OptionalAttrRoute OptionalAttrCustom
  OptionalAttrExceptions OptionalAttrNoArgs.
From SnakeEyes.Palladium Require Import ExpressionFrame ExpressionOwnership ExpressionGraph
  PresenceGraph PresenceRoots PresenceResume PresenceFailure PresenceFaultRoots
  PresenceReroute PresenceRerouteSafety.
From SnakeEyes.Examples.Lookup Require Import Code.
From SnakeEyes.Examples.CFunctions Require Import Code PresenceClients PresenceLiteral
  PresenceBound PresenceFaultClient PresenceRelay PresenceName PresenceRerouteClient PresenceSlot.

Local Open Scope nat_scope.

Module SlotClient.
  Import Watched FailedRead NameSlot.
  Section Check.
    Context `{!refinedcG Σ, !objectsG Σ nat}.
    Variable γ : object_names.
    Variable ptr : nat -> loc.
    Variable why : fault.
    Variable physical : world -> option nat -> iProp Σ.
    Local Notation policy := (tracing_policy heap reserve retirement γ).
    Local Notation frame := (protected_frame γ heap policy).
    Local Notation caller := (PresenceResume.caller true).
    Local Notation mid := (FailedRead.changed).
    Local Notation slot := (NameSlot.model why).

    Variable view : exception_view world nat nat.
    Variable kind : world -> nat -> loc.
    Variable borrow own owned : loc -> nat -> iProp Σ.
    Variable other : nat -> nat -> world -> world -> Prop.
    Variable e : attr_symbols.
    Variable lib : attr_helpers.
    Variable thread : loc.
    Variable vector : vector_symbols.

    Variable nested bare : world -> option nat -> iProp Σ.
    Variable mt : mt_symbols.
    Variable frac : Qp.
    Variable n : Z.
    Local Notation token := (cstring_fraction (mt_message mt) frac mt_context).
    Hypothesis outer_form : forall w err, physical w err ⊣⊢
      recursion_cells thread n 0 ∗ token ∗ bare w err.
    Hypothesis inner_form : forall w err, nested w err ⊣⊢
      recursion_cells thread (n - 1)%Z 0 ∗ bare w err.

    Definition program check api get xdec dec target entry tls checker :=
      (fntbl_entry check (impl_client_has_attr_checked api) ∗
       fntbl_entry api (impl_PyObject_HasAttrWithError get xdec) ∗
       fntbl_entry xdec (ReleaseCode.impl_Py_XDECREF dec) ∗
       fntbl_entry get (optional_attribute e) ∗ attr_checks e ∗
       fntbl_entry (fn_loc target) (impl_client_relay entry) ∗
       attr_helper_entries e lib ∗ noargs_entry vector entry ∗
       mt_vector_code vector mt tls checker)%I.

    Definition services tls :=
      (attr_helper_access slot view physical kind borrow own other e lib thread ∗
       thread_access physical tls thread ∗ indicator_access physical kind thread ∗
       check_live physical owned)%I.

    (* Test the name's Unicode flag, resume the relay through vectorcall,
       select the ternary callback and check the resulting exception.
       The two possible errors reach different caller continuations. *)
    Theorem evaluate_slot check api get xdec dec target entry t cls flags box lookup
        table filename bad tls checker rt a dealloc test guards fn share :
      (0 <= n <= max_int i32)%Z -> attr_custom e target ->
      program check api get xdec dec target entry tls checker -∗ services tls -∗
      mt_tuple_entries mt a rt dealloc test -∗ mt_recursion_code mt guards -∗
      PresenceName.header (ptr 2) (ptr 14) t target cls flags -∗
      PresenceSlot.field cls fn -∗ mt_empty rt share -∗
      PresenceSlot.invoke nested rt (ptr 2) (ptr 14) t target cls flags fn share
        initial (error why) mid -∗
      PresenceFault.required ptr why box lookup table filename bad -∗
      frame caller initial None -∗ physical initial None -∗
      run (CPresence.entry constants check box) (ptr 2,ptr 14)
        (RerouteClient.completed γ ptr why physical table).
    Proof.
      iIntros (Hn Hcustom) "(Hclient & Hapi & Hx & Hget & Hcheck & Hrelay & Hentries & Hfn & Hvector)
        (Haccess & Htls & Hindicator & #Hlive) Htuple Hguards Hheader Hfield Hcount
        Hcall Hservices Hinputs Hw".
      iDestruct (link_mt_vector with "Hvector Htls Hindicator Hlive")
        as "(Hthread & Hdispatch & Hentry & Hcheckfn & Hchecker)".
      iApply (RerouteClient.evaluate γ ptr why physical view kind borrow own owned other
        e lib thread vector check api get xdec dec target entry t cls flags
        box lookup table filename bad Hcustom with "Hclient Hapi Hx Hget Hcheck Hrelay
        Hentries Haccess Hfn Hthread Hdispatch Hheader [-Hservices Hinputs Hw] Hservices Hinputs Hw").
      by iApply (PresenceSlot.through physical nested bare owned mt thread rt frac n
        outer_form inner_form vector a dealloc test guards checker kind (vc_type vector)
        (ptr 2) (ptr 14) t target cls flags fn share initial (error why) mid Hn
        with "Hentry Htuple Hguards Hcheckfn Hchecker Hlive Hfield Hcount Hcall").
    Qed.
  End Check.
End SlotClient.
