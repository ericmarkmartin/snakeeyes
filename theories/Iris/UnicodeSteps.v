From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text WideText Writer FormatSyntax FormatFields UnicodeFormat.
From SnakeEyes.Iris Require Import Contract Bind LengthConversion Writer WriterPut WriterString WriterHandle.

(* The writer sees an object handle H, a source of code units S or an
   address P. The model's payloads never select an instruction. *)
Record operations (Σ : gFunctors) (R H S O E : Type) := Operations {
  push : binding Σ (R * option O * text) (api_result unit E);
  read : binding Σ O text;
  drop : binding Σ O unit;
  bad_point : program Σ (api_result text E);
  from_data : layout -> encoding -> S -> program Σ (api_result O E);
  from_object : FormatSyntax.display -> bool -> H -> program Σ (api_result O E)
}.
Arguments Operations {Σ R H S O E} _ _ _ _ _ _.
Arguments push {Σ R H S O E} _.
Arguments read {Σ R H S O E} _.
Arguments drop {Σ R H S O E} _.
Arguments bad_point {Σ R H S O E} _.
Arguments from_data {Σ R H S O E} _.
Arguments from_object {Σ R H S O E} _.

Section Steps.
  Context {Σ : gFunctors} {W O E R H S P : Type}.
  Variable m : model W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold access : O -> iProp Σ.
  Variable private damaged : R -> text -> iProp Σ.
  Variable receiver unicode : H -> O -> iProp Σ.
  Variable storage : encoding -> S * text -> iProp Σ.
  Variable numeric : modifier -> integer -> Z -> iProp Σ.
  Variable ops : operations Σ R H S O E.
  Local Notation task := (R -> program Σ (api_result text E)).
  Local Notation inputs := (operand (H * O) (S * text) P).
  Local Notation out := (emit (push ops) None).
  Local Notation use := (handle (push ops) (read ops) unicode).
  Local Notation write := (render (push ops) (read ops) (drop ops)).

  Definition require (a : inputs) : iProp Σ :=
    match a with
    | Number size k n => numeric size k n
    | Data k s | Choice k None (Some s) => storage k s
    | TextObject x | Choice _ (Some x) _ => unicode x.1 x.2
    | Show _ x => receiver x.1 x.2
    | Choice _ None None => False%I
    | _ => emp%I
    end.

  Definition rules :=
    (push_spec (writer m) runtime access private damaged (push ops) ∗
     read_spec m runtime access (read ops) ∗
     drop_value_spec runtime hold (release m) (drop ops) ∗
     focus access unicode ∗
     report_spec runtime (fail_text (strings m) BadOrdinal) (bad_point ops) ∗
     (□ ∀ f k s, make_spec runtime hold access (from_data ops f k s.1)
       (decode m k (clip f s.2)) (storage k s)) ∗
     (□ ∀ k alt h x, make_spec runtime hold access (from_object ops k alt h)
       (display m k alt x) (receiver h x)))%I.

  Definition operand_code f (a : operand H S P) : task :=
    match a with
    | Number _ k n => out (number f k n)
    | Point n => if is_codepoint n then out [n] else λ _, bad_point ops
    | Address p => out (address m p)
    | Data k s | Choice k None (Some s) => write (from_data ops f k s) (pad f)
    | TextObject h | Choice _ (Some h) _ => use (string f) h
    | Show k h => write (from_object ops k (alternate (options f)) h) (string f)
    | Choice _ None None => λ _, bad_point ops
    end.
  Definition code (p : piece H S P) : task :=
    match p with
    | Copy s => out s
    | Escape => out [37%Z]
    | Field f a => operand_code f a
    end.
  Definition loan (p : piece (H * O) (S * text) P) : iProp Σ :=
    match p with Field _ a => require a | _ => emp%I end.
  Definition selected (p : piece (H * O) (S * text) P) : piece H S P :=
    match p with
    | Field f (Choice _ (Some h) _) => Field f (TextObject h.1)
    | Field f (Choice k None (Some s)) => Field f (Data k s.1)
    | _ => project fst fst id p
    end.

  Theorem dispatch_rule p :
    rules -∗ step_spec runtime private damaged (step m (project snd snd id p))
      (loan p) (code (selected p)).
  Proof.
    iIntros "(#Hpush & #Hread & #Hdrop & #Hfocus & #Hbad & #Hdata & #Hobj)".
    destruct p as [s| |f [size k n|n|p|k s|x|k [x|] s|k x]].
    - by iApply (literal (writer m) runtime access private damaged (push ops) s emp with "Hpush").
    - by iApply (literal (writer m) runtime access private damaged (push ops) [37%Z] emp with "Hpush").
    - by iApply (literal (writer m) runtime access private damaged (push ops)
        (number f k n) (numeric size k n) with "Hpush").
    - iEval (cbn [step project project_arg selected code operand_code argument]).
      destruct (is_codepoint n).
      + by iApply (literal (writer m) runtime access private damaged (push ops) [n] emp with "Hpush").
      + by iApply (rejected runtime private damaged (fail_text (strings m) BadOrdinal)
          (bad_point ops) emp with "Hbad").
    - by iApply (literal (writer m) runtime access private damaged (push ops)
        (address m p) emp with "Hpush").
    - iPoseProof ("Hdata" $! f k s) as "Hmake".
      by iApply (temporary_rule m runtime hold access private damaged (push ops) (read ops) (drop ops)
        _ _ _ (pad f) with "Hread Hpush Hdrop Hmake").
    - by iApply (borrowed_handle m runtime access private damaged (push ops) (read ops) unicode
        (string f) x.1 x.2 with "Hfocus Hread Hpush").
    - by iApply (borrowed_handle m runtime access private damaged (push ops) (read ops) unicode
        (string f) x.1 x.2 with "Hfocus Hread Hpush").
    - destruct s as [s|].
      + iPoseProof ("Hdata" $! f k s) as "Hmake".
        by iApply (temporary_rule m runtime hold access private damaged (push ops) (read ops) (drop ops)
          _ _ _ (pad f) with "Hread Hpush Hdrop Hmake").
      + iIntros "!>" (r prefix w) "[]".
    - iPoseProof ("Hobj" $! k (alternate (options f)) x.1 x.2) as "Hmake".
      by iApply (temporary_rule m runtime hold access private damaged (push ops) (read ops) (drop ops)
        _ _ _ (string f) with "Hread Hpush Hdrop Hmake").
  Qed.
End Steps.
