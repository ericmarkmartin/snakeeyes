From Stdlib Require Import List ZArith Lia.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs.
Import ListNotations.
Local Open Scope Z_scope.

(* CPython reads bytes through a universal-newline stream. Only LF
   separates lines after this normalization. NUL remains ordinary data. *)
Fixpoint normalize (input : text) : text :=
  match input with
  | [] => []
  | 13 :: 10 :: rest => 10 :: normalize rest
  | 13 :: rest => 10 :: normalize rest
  | c :: rest => c :: normalize rest
  end.

Fixpoint skip_lines (n : nat) (input : text) {struct input} :=
  match n, input with
  | O, _ => input
  | _, [] => []
  | S k, c :: rest => skip_lines (if c =? 10 then k else n) rest
  end.

Fixpoint first_line (input : text) : text :=
  match input with
  | [] => []
  | 10 :: _ => [10]
  | c :: rest => c :: first_line rest
  end.

Definition strip_bom (input : text) :=
  match input with 239 :: 187 :: 191 :: rest => rest | _ => input end.

(* Long lines preceding the target are skipped in full. The requested
   line is read just once into a 1000-byte buffer including its NUL. *)
Definition select (line : Z) (input : text) :=
  if line <=? 0 then None else
  match skip_lines (Z.to_nat (line - 1)) (normalize input) with
  | [] => None
  | c :: rest =>
      let chunk := firstn 999 (first_line (c :: rest)) in
      Some (if line =? 1 then strip_bom chunk else chunk)
  end.

Lemma strip_bound input : (length (strip_bom input) <= length input)%nat.
Proof.
  unfold strip_bom. repeat match goal with
  | |- context [match ?x with _ => _ end] => destruct x; simpl
  end; lia.
Qed.

Lemma selected_bound line input bytes :
  select line input = Some bytes -> (length bytes <= 999)%nat.
Proof.
  unfold select. destruct (_ <=? _); [discriminate|].
  destruct (skip_lines _ _) as [|c rest]; [discriminate|].
  intros H. injection H as <-. destruct (line =? 1).
  - eapply Nat.le_trans; [apply strip_bound|]. exact (firstn_le_length 999 (first_line (c :: rest))).
  - exact (firstn_le_length 999 (first_line (c :: rest))).
Qed.

Example crlf : select 2 [97;13;10;98;13;99] = Some [98;10].
Proof. reflexivity. Qed.
Example no_last_line : select 2 [97;10] = None.
Proof. reflexivity. Qed.
Example nul : select 1 [239;187;191;97;0;98] = Some [97;0;98].
Proof. reflexivity. Qed.

Record source := Source {
  bytes : text;
  detected_encoding : option text
}.
Definition encoding src :=
  match detected_encoding src with
  | None => [117;116;102;45;56]
  | Some name => name
  end.
Definition replace : text := [114;101;112;108;97;99;101].

(* Failure of a diagnostic operation can itself trigger cleanup. *)
Definition quiet {W A E} (clear : E -> W -> W -> Prop) (action : effect W A E)
    (w : W) (out : option A) (after : W) :=
  match out with
  | Some x => action w (Returned x) after
  | None => exists e mid, action w (Raised e) mid /\ clear e mid after
  end.

Record source_model (W O E : Type) := {
  codecs : codec_model W O E;
  clear : E -> W -> W -> Prop;
  release : O -> option E -> W -> W -> Prop;
  (* Opening, tokenizer, seek and read effects. Encoding detection
     can return a name and leave a tokenizer exception pending. *)
  load : O -> W -> option source -> option E -> W -> Prop;
  (* Decoding an actual line with an existing diagnostic. A failed
     decoder is cleared, whereas a successful one can leave it set. *)
  decode_with_error : E -> text -> text -> W -> option O -> option E -> W -> Prop
}.
Arguments codecs {W O E} _.
Arguments clear {W O E} _.
Arguments release {W O E} _.
Arguments load {W O E} _.
Arguments decode_with_error {W O E} _.

Section Program.
  Context {W O E : Type}.
  Variable model : source_model W O E.

  Definition decode_path := decode_call (codecs model) Filesystem None.

  Definition decode_line src :=
    decode_call (codecs model) (Named (Some (encoding src))) (Some replace).

  Definition absent (w : W) (out : option O) (err : option E) (after : W) :=
    out = None /\ err = None /\ after = w.

  Definition extract src chunk (pending : option E) w out err after :=
    match pending with
    | None => err = None /\ quiet (clear model) (decode_line src chunk) w out after
    | Some e =>
        decode_with_error model e (encoding src) chunk w out err after /\
        (out = None -> err = None)
    end.

  Definition read_line file line w (out : option O) (err : option E) after :=
    if line <=? 0 then absent w out err after else
    exists src pending ready, load model file w src pending ready /\
      match src with
      | None => out = None /\ err = pending /\ after = ready
      | Some data =>
          (detected_encoding data = None -> pending = None) /\
          match select line (bytes data) with
          | None => out = None /\ err = pending /\ after = ready
          | Some chunk => extract data chunk pending ready out err after
          end
      end.

  Definition program_text (filename : option text) line w out err after :=
    match filename with
    | None => absent w out err after
    | Some raw =>
        exists file decoded, quiet (clear model) (decode_path raw) w file decoded /\
          match file with
          | None => absent decoded out err after
          | Some obj =>
              exists mid, read_line obj line decoded out err mid /\
                release model obj err mid after /\
                match out with
                | Some x => exists s, string_view (strings (codecs model)) after x s
                | None => True
                end
          end
    end.

  Lemma read_selected file line w x err after :
    read_line file line w (Some x) err after ->
    0 < line /\ exists src pending ready chunk,
      load model file w (Some src) pending ready /\
      select line (bytes src) = Some chunk /\ (length chunk <= 999)%nat /\
      extract src chunk pending ready (Some x) err after.
  Proof.
    unfold read_line. destruct (line <=? 0) eqn:Hline; [intros [H _]; discriminate|].
    intros H. split; [now apply Z.leb_gt|].
    destruct H as [[src|] [pending [ready [Hload Hrest]]]]; [|destruct Hrest as [H _]; discriminate].
    destruct Hrest as [_ Hrest].
    destruct (select line (bytes src)) as [chunk|] eqn:Hselect; [|destruct Hrest as [H _]; discriminate].
    exists src, pending, ready, chunk. split; [assumption|]. split; [assumption|].
    split; [eapply selected_bound; exact Hselect|exact Hrest].
  Qed.

  Lemma text_result filename line w x err after :
    program_text filename line w (Some x) err after ->
    0 < line /\ exists raw s, filename = Some raw /\
      string_view (strings (codecs model)) after x s.
  Proof.
    destruct filename as [raw|]; [|intros [H _]; discriminate].
    intros [[obj|] [decoded [Hdecode H]]]; [|destruct H as [H _]; discriminate].
    destruct H as [mid [Hread [_ [s Hs]]]]. apply read_selected in Hread.
    split; [tauto|]. exists raw, s. auto.
  Qed.

  Lemma no_line filename line w out err after :
    filename = None \/ line <= 0 ->
    program_text filename line w out err after -> out = None /\ err = None.
  Proof.
    destruct filename as [raw|]; [|intros _ [-> [-> _]]; auto].
    intros [H|Hline]; [discriminate|].
    intros [[obj|] [decoded [_ H]]]; [|destruct H as [-> [-> _]]; auto].
    destruct H as [mid [Hread _]]. unfold read_line in Hread.
    apply Z.leb_le in Hline. rewrite Hline in Hread. unfold absent in Hread. tauto.
  Qed.

  Lemma clean_detection file line w out err after :
    (forall src pending ready, load model file w src pending ready -> pending = None) ->
    read_line file line w out err after -> err = None.
  Proof.
    intros Hclean. unfold read_line. destruct (line <=? 0); [intros [_ [H _]]; assumption|].
    intros [[data|] [pending [ready [Hload H]]]]; specialize (Hclean _ _ _ Hload); subst pending.
    - destruct H as [_ H]. destruct (select _ _); simpl in H; tauto.
    - tauto.
  Qed.
End Program.
