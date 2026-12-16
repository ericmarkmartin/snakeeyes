From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text.
From SnakeEyes.Iris Require Import Contract Bind Adoption MessageProduction StreamRoute StreamWrite.
From SnakeEyes.CAPI Require Import Unary Binding BuildInput MessageLink.
Require SnakeEyes.Iris.FormatStream.
From SnakeEyes.CPython Require Import IndexError SysFormatCode.
Local Open Scope string_scope.

(* The two public functions supply different keys and C output files.
   The same control flow and call table serve both channels. *)
Record stream_symbols := StreamSymbols {
  stream_runtime : loc;
  stream_method : loc;
  stream_decode : loc;
  stream_build : loc;
  stream_dec : loc;
  stream_xdec : loc;
  stream_reset : loc;
  stream_take : loc;
  stream_put : loc;
  stream_lookup : loc;
  stream_thread : loc;
  stream_raw : loc;
  stream_helper : loc
}.

Definition send_body e :=
  impl_sys_pyfile_write_unicode (stream_runtime e) (stream_method e) (stream_dec e).

Definition stream_body e :=
  impl_sys_format (stream_decode e) (stream_build e) (stream_dec e) (stream_xdec e)
    (stream_reset e) (stream_take e) (stream_put e) (stream_lookup e)
    (stream_thread e) (stream_raw e) (stream_helper e).

Definition write_name (r : loc) :=
  (((((((Val r at{struct_runtime} "static_objects")
    at{struct_statics} "singletons") at{struct_singletons} "strings")
    at{struct_strings} "identifiers") at{struct_identifiers} "_py_write")
    at{struct_write_name} "_ascii") at{struct_literal_ascii} "ob_base")%E.

Definition write_addr (r : loc) :=
  ((((((r at{struct_runtime}ₗ "static_objects")
    at{struct_statics}ₗ "singletons") at{struct_singletons}ₗ "strings")
    at{struct_strings}ₗ "identifiers") at{struct_identifiers}ₗ "_py_write")
    at{struct_write_name}ₗ "_ascii") at{struct_literal_ascii}ₗ "ob_base".

Definition method_call e (file msg : loc) :=
  Call (Val (stream_method e)) [Val file; Val (write_addr (stream_runtime e)); Val msg].

Definition sys_format (fn key fp : loc) (a : format_arg * loc) :=
  Call (Val fn) [Val key; Val fp; Val a.1.1; Val a.2].

Section Bindings.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable ptr : O -> loc.
  Variable e : stream_symbols.

  Lemma read_write_name r :
    loc_in_bounds r (ly_size struct_runtime) -∗
    subobject (write_name r) (write_addr r) struct__object.
  Proof.
    iIntros "#Hr". rewrite /write_name /write_addr.
    do 7 (iApply read_subobject; first by eexists).
    iIntros "!>" (Φ) "HΦ". iApply @wp_value. by iApply "HΦ".
  Qed.

  (* CPython keeps each object at its address while the strong reference
     is live. Obtain the comparison permission from the post-call state. *)
  Definition physical :=
    (□ ∀ p x w, owned p x -∗ runtime w None -∗
      ⌜p = ptr x⌝ ∗ loc_in_bounds p 0 ∗ owned p x ∗ runtime w None)%I.

  Definition object_value (out : api_result O E) (v : val) : iProp Σ :=
    match out with
    | Returned x => ⌜v = val_of_loc (ptr x) /\ (ptr x).2 ≠ 0⌝ ∗ loc_in_bounds (ptr x) 0
    | Raised _ => ⌜val_to_loc v = Some NULL_loc⌝
    end%I.

  Lemma inspect_result v Φ :
    physical -∗ run (adopt runtime pointer_value owned) v Φ -∗
    ∃ out, object_value out v ∗ Φ out.
  Proof.
    iIntros "#Hphysical H". iDestruct "H" as ([x|err] w) "(Hr & Hw & Hk)".
    - iDestruct "Hr" as (p [Hv Hnz]) "Hroot".
      iDestruct ("Hphysical" with "Hroot Hw") as "(-> & #Hb & Hroot & Hw)".
      destruct (val_of_to_loc _ _ Hv) as [->|[_ Heq]]; last by rewrite Heq in Hnz.
      iExists (Returned x). iSplitR; first by iSplit; [iPureIntro|iExact "Hb"].
      iApply ("Hk" with "[Hroot] Hw"). iExists (ptr x). by iFrame.
    - iDestruct "Hr" as %Hv. iExists (Raised err). iSplit; first done.
      by iApply ("Hk" with "[] Hw").
  Qed.

  Definition take t : program Σ val :=
    caesium_binding (λ _, call_ptr (stream_take e) t)
      (λ v r, v = r /\ is_Some (val_to_loc v)).
  Definition put (t : loc) : binding Σ val unit :=
    projected_binding (λ v, Call (Val (stream_put e)) [Val t; Val v]) (λ _, tt).
  Definition reset t : program Σ unit :=
    projected_binding (λ _, call_ptr (stream_reset e) t) (λ _, tt).
  Definition drop : binding Σ O unit :=
    projected_binding (λ x, call_ptr (stream_dec e) (ptr x)) (λ _, tt).
  Definition lookup key : program Σ (api_result O E) :=
    capture runtime pointer_value owned
      (projected_binding (λ _, call_ptr (stream_lookup e) key) id).
  Definition write file : binding Σ O (api_result O E) :=
    capture runtime pointer_value owned
      (projected_binding (λ msg, method_call e (ptr file) (ptr msg)) id).

  (* A successful UTF-8 loan supplies a non-null pointer even for an
     empty string. The actual bytes are borrowed until fputs returns. *)
  Definition utf8_value (out : api_result (loc * text) E) (v : val) : iProp Σ :=
    match out with
    | Returned (p,_) => ⌜v = val_of_loc p /\ p.2 ≠ 0⌝ ∗ loc_in_bounds p 0
    | Raised _ => ⌜val_to_loc v = Some NULL_loc⌝
    end%I.

  Definition cache : binding Σ O (api_result (loc * text) E).
  Proof.
    refine {| run := λ msg Φ, (WP call_ptr (stream_decode e) (ptr msg)
      {{ v, ∃ out, utf8_value out v ∗ Φ out }})%I |}.
    iIntros (msg Φ Ψ) "H Hk". iApply (wp_wand with "H").
    iIntros (v) "H". iDestruct "H" as (out) "[Hv H]".
    iExists out. iFrame. by iApply "Hk".
  Defined.
  Definition raw (fp : loc) : binding Σ loc (api_result unit E) :=
    projected_binding (λ p : loc, Call (Val (stream_raw e)) [Val p; Val fp]) (λ _, Returned tt).

  Definition deliver t key fp :=
    StreamRoute.deliver (reset t) (lookup key) (transmit write drop)
      (recover cache (raw fp)) drop.
  Definition worker t key fp :=
    Iris.FormatStream.implement (take t) (put t)
      (produce runtime owned (cursor_call (stream_build e))) drop (reset t)
      (lookup key) write cache (raw fp).
End Bindings.
