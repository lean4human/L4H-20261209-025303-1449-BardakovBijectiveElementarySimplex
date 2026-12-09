import Target

private theorem incident_at_left {n : ℕ} (e : BardakovSimplex.Edge n)
    (h : e.val.2.val - 1 < n) :
    BardakovSimplex.incident e.val.1 ⟨e.val.2.val - 1, h⟩ = e := by
  have he : e.val.1.val < e.val.2.val := e.property
  have hslot : ¬ e.val.2.val - 1 < e.val.1.val := by omega
  apply Subtype.ext
  simp only [BardakovSimplex.incident, Fin.val_mk, dite_eq_right hslot]
  congr 1
  apply Fin.ext
  change e.val.2.val - 1 + 1 = e.val.2.val
  omega

private theorem incident_at_right {n : ℕ} (e : BardakovSimplex.Edge n)
    (h : e.val.1.val < n) :
    BardakovSimplex.incident e.val.2 ⟨e.val.1.val, h⟩ = e := by
  apply Subtype.ext
  simp [BardakovSimplex.incident, show e.val.1.val < e.val.2.val from e.property]

private def inSlot {n : ℕ} {G : Type*} (k : Fin n) (f : G → G)
    (x : Fin n → G) (i : Fin n) : G :=
  if i = k then f (x i) else x i

private theorem act_inSlot_apply {n : ℕ} {G : Type*} (k : Fin n) (f : G → G)
    (v : Fin (n + 1)) (x : BardakovSimplex.Edge n → G) (e : BardakovSimplex.Edge n) :
    BardakovSimplex.act (inSlot k f) v x e =
      if (v = e.val.1 ∧ e.val.2.val - 1 = k.val) ∨
          (v = e.val.2 ∧ e.val.1.val = k.val) then f (x e) else x e := by
  have hends : e.val.1 ≠ e.val.2 := by
    intro he
    have hlt : e.val.1.val < e.val.2.val := e.property
    rw [he] at hlt
    exact Nat.lt_irrefl _ hlt
  by_cases hl : v = e.val.1
  · subst v
    simp [BardakovSimplex.act, inSlot, Fin.ext_iff, incident_at_left, hends]
  · by_cases hr : v = e.val.2
    · subst v
      simp [BardakovSimplex.act, inSlot, Fin.ext_iff, incident_at_right, Ne.symm hends]
    · simp [BardakovSimplex.act, hl, hr]

private theorem act_inSlot_commutes {n : ℕ} {G : Type*} (k : Fin n) (f : G → G)
    (v w : Fin (n + 1)) (x : BardakovSimplex.Edge n → G) :
    BardakovSimplex.act (inSlot k f) v (BardakovSimplex.act (inSlot k f) w x) =
      BardakovSimplex.act (inSlot k f) w (BardakovSimplex.act (inSlot k f) v x) := by
  funext e
  simp only [act_inSlot_apply]
  split_ifs <;> rfl

private theorem foldl_eq_foldr_of_pairwise_commuting {V X : Type*} (F : V → X → X)
    (comm : ∀ v w x, F v (F w x) = F w (F v x)) (vertices : List V) (x : X) :
    vertices.foldl (fun y v => F v y) x = vertices.foldr F x := by
  have move (v : V) (vs : List V) (y : X) : vs.foldr F (F v y) = F v (vs.foldr F y) := by
    induction vs with
    | nil => rfl
    | cons w ws ih => simp only [List.foldr_cons, ih, comm w v]
  induction vertices generalizing x with
  | nil => rfl
  | cons v vs ih => simp only [List.foldl_cons, List.foldr_cons, ih, move]

theorem wishpool_solution : wishpool_target_prop := by
  intro G _ n hn
  constructor
  · rintro ⟨R, _, _, _, hperm⟩
    by_contra! hone
    apply hperm
    refine ⟨Equiv.refl _, fun x i => ?_⟩
    exact (hone (R x i)).trans (hone (x i)).symm
  · rintro ⟨a, ha⟩
    let k : Fin n := ⟨0, by omega⟩
    let R := inSlot k (fun t : G => a * t)
    let S := inSlot k (fun t : G => a⁻¹ * t)
    have left : Function.LeftInverse S R := by
      intro x
      funext i
      by_cases hi : i = k <;> simp [S, R, inSlot, hi, ← mul_assoc]
    have right : Function.RightInverse S R := by
      intro x
      funext i
      by_cases hi : i = k <;> simp [S, R, inSlot, hi, ← mul_assoc]
    refine ⟨R, ⟨left.injective, right.surjective⟩, ?_, ?_, ?_⟩
    · intro x
      exact foldl_eq_foldr_of_pairwise_commuting _ (act_inSlot_commutes k _) _ x
    · exact ⟨k, fun x i hi => ite_eq_right hi⟩
    · rintro ⟨σ, hσ⟩
      exact ha (by simpa [R, inSlot] using hσ (fun _ => (1 : G)) k)
