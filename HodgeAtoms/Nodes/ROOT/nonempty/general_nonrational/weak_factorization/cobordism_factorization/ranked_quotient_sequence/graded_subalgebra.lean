module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Basic

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

universe u

/-- Quasicoherent subsheaves of the homogeneous components of a graded quasicoherent algebra
which contain the unit and are closed under multiplication form a graded quasicoherent algebra,
with a morphism to the given algebra given by the inclusions. -/
theorem exists_gradedSubalgebra {Y : Scheme.{u}}
    (B : TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra Y)
    (M : ℕ → Y.Modules) [∀ n, (M n).IsQuasicoherent] (incl : ∀ n, M n ⟶ B.obj.toMon.X n)
    [∀ n, Mono (incl n)]
    (one : 𝟙_ Y.Modules ⟶ M 0) (hone : one ≫ incl 0 = B.obj.toMon.one)
    (mul : ∀ i j, M i ⊗ M j ⟶ M (i + j))
    (hmul : ∀ i j, mul i j ≫ incl (i + j) = (incl i ⊗ₘ incl j) ≫ B.obj.toMon.mul i j) :
    ∃ (D : TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra Y) (hD : D.obj.X = M)
      (φ : D ⟶ B), ∀ n, φ.hom.hom.hom n = eqToHom (congrFun hD n) ≫ incl n := by
  have hdeg : ∀ {i j : ℕ} (h : i = j),
      eqToHom (congrArg M h) ≫ incl j = incl i ≫ eqToHom (congrArg B.obj.toMon.X h) := by
    intro i j h
    subst h
    simp
  have one_mul : ∀ n, (one ▷ M n) ≫ mul 0 n =
      (λ_ (M n)).hom ≫ eqToHom (congrArg M (zero_add n).symm) := by
    intro n
    have e : (one ▷ M n) ≫ (incl 0 ⊗ₘ incl n) =
        (𝟙_ Y.Modules ◁ incl n) ≫ (B.obj.toMon.one ▷ B.obj.toMon.X n) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, hone, tensorHom_def']
    rw [← cancel_mono (incl (0 + n)), Category.assoc, hmul, ← Category.assoc, e, Category.assoc,
      Category.assoc, hdeg (zero_add n).symm]
    refine (congrArg _ (Mon.one_mul B.obj.toMon n)).trans ?_
    exact leftUnitor_naturality_assoc (incl n) _
  have mul_one : ∀ n, (M n ◁ one) ≫ mul n 0 =
      (ρ_ (M n)).hom ≫ eqToHom (congrArg M (add_zero n).symm) := by
    intro n
    have e : (M n ◁ one) ≫ (incl n ⊗ₘ incl 0) =
        (incl n ▷ 𝟙_ Y.Modules) ≫ (B.obj.toMon.X n ◁ B.obj.toMon.one) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, hone, tensorHom_def]
    rw [← cancel_mono (incl (n + 0)), Category.assoc, hmul, ← Category.assoc, e, Category.assoc,
      Category.assoc, hdeg (add_zero n).symm]
    refine (congrArg _ (Mon.mul_one B.obj.toMon n)).trans ?_
    exact rightUnitor_naturality_assoc (incl n) _
  have mul_assoc : ∀ i j k, (mul i j ▷ M k) ≫ mul (i + j) k =
      (α_ (M i) (M j) (M k)).hom ≫ (M i ◁ mul j k) ≫ mul i (j + k) ≫
        eqToHom (congrArg M (add_assoc i j k).symm) := by
    intro i j k
    have h1 : ((mul i j ▷ M k) ≫ mul (i + j) k) ≫ incl (i + j + k) =
        ((incl i ⊗ₘ incl j) ⊗ₘ incl k) ≫
          (B.obj.toMon.mul i j ▷ B.obj.toMon.X k) ≫ B.obj.toMon.mul (i + j) k := by
      rw [Category.assoc, hmul, ← tensorHom_id, ← Category.assoc,
        tensorHom_comp_tensorHom, Category.id_comp, hmul]
      rw [← tensorHom_id, ← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id]
    have h2 : (M i ◁ mul j k) ≫ mul i (j + k) ≫ incl (i + (j + k)) =
        (incl i ⊗ₘ (incl j ⊗ₘ incl k)) ≫
          (B.obj.toMon.X i ◁ B.obj.toMon.mul j k) ≫ B.obj.toMon.mul i (j + k) := by
      rw [hmul, ← id_tensorHom, ← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp,
        hmul]
      rw [← id_tensorHom, ← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id]
    rw [← cancel_mono (incl (i + j + k)), h1]
    simp only [Category.assoc]
    rw [hdeg (add_assoc i j k).symm, reassoc_of% h2]
    have h := Mon.mul_assoc B.obj.toMon i j k
    refine (congrArg (_ ≫ ·) h).trans ?_
    exact associator_naturality_assoc (incl i) (incl j) (incl k) _
  have mul_comm : ∀ i j, (β_ (M i) (M j)).hom ≫ mul j i =
      mul i j ≫ eqToHom (congrArg M (add_comm i j)) := by
    intro i j
    rw [← cancel_mono (incl (j + i)), Category.assoc, hmul, Category.assoc,
      hdeg (add_comm i j), reassoc_of% (hmul i j)]
    have h := CommMon.mul_comm B.obj i j
    refine Eq.trans ?_ (congrArg (_ ≫ ·) h)
    exact (BraidedCategory.braiding_naturality_assoc (incl i) (incl j) _).symm
  let M' : GradedObject ℕ Y.Modules := M
  let := GradedObject.monObjOfHomogeneous M one mul one_mul mul_one mul_assoc
  have := GradedObject.isCommMonObj_monObjOfHomogeneous M one mul one_mul mul_one mul_assoc
    mul_comm
  let D : TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra Y :=
    ⟨CommMon.mk M', (TauCeti.AlgebraicGeometry.isGradedQuasicoherentAlgebra_iff _).2
      inferInstance⟩
  let f : M' ⟶ B.obj.toMon.X := incl
  have hf : IsMonHom f := by
    refine GradedObject.isMonHom_of_homogeneous f ?_ fun i j => ?_
    · have h1 : (Mon.mk M').one = one :=
        Mon.one_mk_monObjOfHomogeneous M one mul one_mul mul_one mul_assoc
      have h2 := hone
      rw [← h1, Mon.one_eq, Mon.one_eq] at h2
      rw [Category.assoc] at h2
      exact (cancel_epi _).1 h2
    · have h1 : (Mon.mk M').mul i j = mul i j :=
        Mon.mul_mk_monObjOfHomogeneous M one mul one_mul mul_one mul_assoc i j
      have h2 := hmul i j
      rw [← h1, Mon.mul_eq, Mon.mul_eq] at h2
      rw [Category.assoc] at h2
      exact h2
  let φ : D ⟶ B := ObjectProperty.homMk (CommMon.homMk (Mon.Hom.mk' f hf.one_hom hf.mul_hom))
  exact ⟨D, rfl, φ, fun n => by simp [φ]; rfl⟩

end HodgeAtoms
