From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Text Errors FormattedErrors.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Errors.
From SnakeEyes.CPython Require Import ReferenceCounts CountedIdentity Thread ThreadCounts DiagnosticCode
  DiagnosticString DiagnosticServices DiagnosticLiteral DiagnosticCounts MessageCounts
  UnicodeString UnicodeApi UnicodeDiagnostic UTF8ASCII UTF8Final BadArgumentCode BadArgument BadArgumentASCII.
From SnakeEyes.Examples.Errors Require Import Code.

Section Counts.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id} {E : Type}.
  Local Notation heap := (object_heap Id).
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : heap -> Id -> nat.
  Variable instance : E -> Id.
  Variable tls t : loc.
  Variable rest : heap -> iProp Σ.
  Variable finalize : Id -> option E -> heap -> heap -> Prop.
  Variable receiver : loc -> Id -> iProp Σ.
  Variable em : error_format heap Id E.
  Variable runtime : heap -> option E -> iProp Σ.
  Local Notation inner := (thread_runtime γ ptr outside instance tls t rest).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation model := (exceptions_api em).
  Local Notation codec := (message_codec model).
  Local Notation cls := (builtin_class model BadArgument).

  (* Link the null check and actual Py_DECREF inside _PyErr_SetString
     to the thread's counted objects, including the last-reference case. *)
  Theorem wp_bad_argument_counts cell h msg calls set get u e client api core rt dealloc check w :
    preserves_error_classes em -> ascii_codec_effect codec ->
    message_compatible outside finalize em ->
    fntbl_entry client (impl_client_bad_argument api) -∗
    fntbl_entry api (impl_PyErr_BadArgument cell msg set get) -∗
    fntbl_entry get (impl__PyThreadState_GET tls) -∗ fntbl_entry set (string_body calls) -∗
    fntbl_entry (str_decode calls) (unicode_string_body u) -∗ strlen_spec (str_length u) -∗
    install_helpers γ ptr outside instance tls t rest finalize receiver em calls dealloc check -∗
    literal_access model runtime inner receiver cls cell h msg bad_argument_bytes -∗
    ascii_input codec inner owned e (str_stateful u) core rt msg bad_argument_bytes w -∗
    runtime w None -∗ WP Call (Val client) [] {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗
      raised_post runtime (set_string model cls bad_argument_bytes w) }}.
  Proof.
    iIntros (Hkeep Heffect Hmsg) "Hclient Hapi Hget Hset Hdecode Hlen Hinstall Haccess Hinput Hw".
    iPoseProof (counted_thread_access γ ptr outside instance tls t rest) as "#Htls".
    iPoseProof (counted_message_actions _ _ _ _ _ _ _ _ _ _ _ _ _ Hmsg with "Hinstall")
      as "Hactions".
    iApply (wp_client_bad_argument_ascii em runtime inner receiver owned cell h msg
      (StringSite calls set get tls t) u e client api core rt w Hkeep Heffect
      with "Hclient Haccess [Hapi Hget Hset Hactions Hdecode Hlen Hinput] Hw").
    by iFrame "Hapi Hget Hset Htls Hactions Hdecode Hlen Hinput".
  Qed.
End Counts.
