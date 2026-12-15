From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Number SequenceStorage
  DictWalk DictStorage Mutation HashProbe ProbeStorage DictUpdate IdentityTable DictStorageUpdate.
From SnakeEyes.Iris Require Import Contract Effects Ownership SequenceStorage DictStorage
  GraphHandles GraphIndicator GraphRoots Realization DictionaryState HashProbe DictUpdate.

Section Storage.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variable target exc : Id.
  Context {maximum : Z}.
  Variable common : hash_value maximum.
  Local Notation state := (dictionary_world Id).
  Local Notation hash := (hash_value maximum).
  Local Notation m := (updates target exc common).
  Local Notation runtime := (dictionary_runtime γ η κ δ target exc).
  Local Notation hold := (root γ).

  Definition hash_key : binding Σ Id (api_result hash Id) := pure_binding (λ _, common).
  Definition check_empty := read_dictionary γ η κ (@empty_layout Id _ _).
  Definition search_projection (w : state) (a : Id * Id * hash)
      : api_result (option (Id * Id)) Id := Returned (search_rows w a.1.1 a.1.2).
  Definition find_row := read_dictionary γ η κ search_projection.
  Definition storage_search := search_binding hash_key check_empty find_row.

  Lemma safe_hash : hash_safe (direct exc common) (allowed target).
  Proof.
    intros w x key h mid Hvalid [Hhash Hmid]. by subst.
  Qed.

  Lemma safe_compare x key : collision_safe (direct exc common) Dictionary x key (allowed target).
  Proof.
    intros h pos w stamp i resident b mid _ Hplan.
    exact (False_ind _ (no_collision exc common w x key h pos stamp i resident Hplan)).
  Qed.

  Lemma empty_correct :
    ⊢ empty_spec m runtime hold check_empty.
  Proof.
    iIntros "!>" (x w _) "Hx Hw".
    iApply (read_current _ _ _ _ _ _ _ _ _ _ _ with "Hw"). iIntros "Hw". by iFrame.
  Qed.

  Lemma find_correct :
    ⊢ known_spec (direct exc common) Dictionary runtime hold (allowed target) find_row.
  Proof.
    iIntros "!>" (x key h w _) "Hx Hk Hw".
    iApply (read_current _ _ _ _ _ _ _ _ _ _ _ with "Hw"). iIntros "Hw".
    iExists w. iFrame. iPureIntro. by apply direct_at.
  Qed.

  Lemma hash_correct :
    ⊢ unary_spec runtime (graph_handle γ) (compute_hash (direct exc common)) hash_key.
  Proof.
    iIntros "!>" (key y w) "Hk Hw". iExists w. by iFrame.
  Qed.

  Lemma search_correct :
    ⊢ search_spec m runtime hold storage_search.
  Proof.
    iApply (implement_search m runtime hold _ _ _ safe_hash with "[] [] []").
    - iApply hash_correct.
    - iApply empty_correct.
    - iApply find_correct.
  Qed.

  Lemma retain_correct :
    ⊢ retain_spec m runtime hold (retain_inputs γ).
  Proof.
    iIntros "!>" (key v w) "Hk Hv Hw".
    iDestruct (owned_live with "Hw Hk") as %Hkey.
    iDestruct (owned_live with "Hw Hv") as %Hlive.
    iApply (pin_live _ _ _ _ _ _ _ _ _ _ Hkey with "Hw"). iIntros "Hw Hkey".
    iApply (pin_live _ _ _ _ _ _ _ _ _ _ Hlive with "Hw"). iIntros "Hw Hvalue".
    iExists w. by iFrame.
  Qed.

  Lemma missing_correct :
    ⊢ missing_spec m runtime hold (reject_missing γ δ exc).
  Proof.
    iIntros "!>" (key w) "Hk Hw". iDestruct (reserve_live with "Hw") as %Hlive.
    iPoseProof (graph_raise_spec γ δ heap (extra γ η κ target exc) w None exc Hlive
      with "Hw") as "H".
    iApply (run_wand (graph_raise γ δ) with "H"). iIntros (u) "Hw".
    iExists w. iFrame. iPureIntro. by exists exc.
  Qed.
End Storage.
