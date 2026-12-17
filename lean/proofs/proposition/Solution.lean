import Target
import ProductBasisData

open scoped BigOperators

private def coordinateInner {n : ℕ} (x y : Fin n → ℂ) : ℂ :=
  ∑ j, star (x j) * y j

private noncomputable def normalizedVector {n : ℕ} (x : Fin n → ℤ) : Fin n → ℂ :=
  fun j => ((Real.sqrt (integerDot x x : ℝ))⁻¹ : ℝ) * (x j : ℂ)

private theorem normalizedInner {n : ℕ} (x y : Fin n → ℤ) :
    coordinateInner (normalizedVector x) (normalizedVector y) =
      ((((Real.sqrt (integerDot x x : ℝ))⁻¹ : ℝ) *
        ((Real.sqrt (integerDot y y : ℝ))⁻¹ : ℝ) : ℝ) : ℂ) *
      (integerDot x y : ℂ) := by
  simp only [coordinateInner, normalizedVector, Complex.ofReal_mul, star_mul, star_intCast,
    Complex.star_def, Complex.conj_ofReal]
  have castDot : (integerDot x y : ℂ) = ∑ j, (x j : ℂ) * (y j : ℂ) := by
    simp only [integerDot,Int.cast_sum,Int.cast_mul]
  rw [castDot,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem normalizedInner_diagonal {n : ℕ} {x : Fin n → ℤ}
    (pos : 0 < integerDot x x) :
    coordinateInner (normalizedVector x) (normalizedVector x) = 1 := by
  have pos' : (0 : ℝ) < integerDot x x := by exact_mod_cast pos
  have root : 0 < Real.sqrt (integerDot x x : ℝ) := Real.sqrt_pos.2 pos'
  have square : Real.sqrt (integerDot x x : ℝ) * Real.sqrt (integerDot x x : ℝ) =
      (integerDot x x : ℝ) := Real.mul_self_sqrt pos'.le
  have eq : (Real.sqrt (integerDot x x : ℝ))⁻¹ * (Real.sqrt (integerDot x x : ℝ))⁻¹ *
      (integerDot x x : ℝ) = 1 := by
    calc
      _ = (Real.sqrt (integerDot x x : ℝ))⁻¹ * (Real.sqrt (integerDot x x : ℝ))⁻¹ *
          (Real.sqrt (integerDot x x : ℝ) * Real.sqrt (integerDot x x : ℝ)) :=
        congrArg (fun t : ℝ => (Real.sqrt (integerDot x x : ℝ))⁻¹ *
          (Real.sqrt (integerDot x x : ℝ))⁻¹ * t) square.symm
      _ = 1 := by field_simp
  rw [normalizedInner]
  exact_mod_cast eq

private theorem normalizedInner_eq_zero {n : ℕ} {x y : Fin n → ℤ}
    (posX : 0 < integerDot x x) (posY : 0 < integerDot y y) :
    coordinateInner (normalizedVector x) (normalizedVector y) = 0 ↔ integerDot x y = 0 := by
  have posX' : (0 : ℝ) < integerDot x x := by exact_mod_cast posX
  have posY' : (0 : ℝ) < integerDot y y := by exact_mod_cast posY
  have nonscale : ((((Real.sqrt (integerDot x x : ℝ))⁻¹ : ℝ) *
      ((Real.sqrt (integerDot y y : ℝ))⁻¹ : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 posX').ne')
      (inv_ne_zero (Real.sqrt_pos.2 posY').ne'))
  rw [normalizedInner, mul_eq_zero, or_iff_right nonscale]
  norm_cast

private theorem pairwiseContextOrthogonality_bound (s : Finset CounterexampleLabel)
    (pairwise : (s : Set CounterexampleLabel).Pairwise
      (fun u v => integerDot (contextVector u) (contextVector v) = 0)) :
    s.card ≤ 8 := by
  let rays := s.image Prod.fst
  have pairwiseSupports : (rays : Set CounterexampleRay).PairwiseDisjoint cabelloSupport := by
    intro u hu v hv different
    obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp hu
    obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp hv
    subst u
    subst v
    have unequal : a ≠ b := fun he => different (congrArg Prod.fst he)
    exact context_orthogonal_disjoint a b different (pairwise ha hb unequal)
  have bound := Finset.card_le_univ (rays.biUnion cabelloSupport)
  rw [Finset.card_biUnion pairwiseSupports] at bound
  simp only [cabelloSupport_card,Finset.sum_const,nsmul_eq_mul,Fintype.card_fin,Nat.cast_id] at bound
  have contained : s ⊆ rays.product (Finset.univ : Finset (Fin 2)) := by
    intro a ha
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha,Finset.mem_univ _⟩
  have size := Finset.card_le_card contained
  change s.card ≤ (rays ×ˢ (Finset.univ : Finset (Fin 2))).card at size
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin] at size
  omega

private def labelEquiv : (Fin 4 × Fin 9) ≃ CounterexampleLabel :=
  finProdFinEquiv.trans (finCongr (by decide : 4*9 = 18*2) |>.trans finProdFinEquiv.symm)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro claimed
  let a (u : Fin 4 × Fin 9) := normalizedVector (cabelloVector (labelEquiv u).1)
  let b (u : Fin 4 × Fin 9) := normalizedVector (contextVector (labelEquiv u))
  have normA (u : Fin 4 × Fin 9) : coordinateInner (a u) (a u) = 1 :=
    normalizedInner_diagonal (cabelloNormPositive (labelEquiv u).1)
  have normB (u : Fin 4 × Fin 9) : coordinateInner (b u) (b u) = 1 :=
    normalizedInner_diagonal (contextNormPositive (labelEquiv u))
  have orth (u v : Fin 4 × Fin 9) :
      coordinateInner (a u) (a v) * coordinateInner (b u) (b v) =
        if u = v then 1 else 0 := by
    by_cases eq : u = v
    · subst v
      simp [normA,normB]
    · rw [ite_eq_right eq]
      rcases productBasis_integer_orthogonal (labelEquiv u) (labelEquiv v)
        (fun he => eq (labelEquiv.injective he)) with left | right
      · have zero : coordinateInner (a u) (a v) = 0 :=
          (normalizedInner_eq_zero (cabelloNormPositive _) (cabelloNormPositive _)).2 left
        rw [zero,zero_mul]
      · have zero : coordinateInner (b u) (b v) = 0 :=
          (normalizedInner_eq_zero (contextNormPositive _) (contextNormPositive _)).2 right
        rw [zero,mul_zero]
  obtain ⟨_, ⟨group, property⟩⟩ := claimed 4 9 (by decide) (by decide) a b normA normB orth
  let lab (j : Fin 9) := labelEquiv (group (0,j))
  have injective : Function.Injective lab := fun i j eq =>
    congrArg Prod.snd (group.injective (labelEquiv.injective eq))
  let labels := Finset.univ.image lab
  have size : labels.card = 9 := by
    rw [Finset.card_image_of_injective _ injective, Finset.card_univ,Fintype.card_fin]
  have ortho : (labels : Set CounterexampleLabel).Pairwise
      (fun u v => integerDot (contextVector u) (contextVector v) = 0) := by
    intro u hu v hv diff
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    have neq : i ≠ j := fun e => diff (congrArg lab e)
    have zero := property 0 i j
    rw [ite_eq_right neq] at zero
    exact (normalizedInner_eq_zero (contextNormPositive _) (contextNormPositive _)).mp zero
  have bound := pairwiseContextOrthogonality_bound labels ortho
  omega
