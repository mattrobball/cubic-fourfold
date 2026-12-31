module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
public import Mathlib.Algebra.Homology.Refinements
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace HodgeAtoms

/-- Pulling back the last differential to a set of generators of degree-zero homology
gives a two-term representative, with the prescribed comparison on both terms. -/
theorem quasiIsoPullbackDouble {A : Type*} [Category* A] [Abelian A]
    (C : CochainComplex A ℤ) (hC : C.IsStrictlyGE (-1))
    (hz : ∀ n, n ≠ -1 → n ≠ 0 → IsZero (C.homology n))
    {B N : A} (u : B ⟶ C.cycles 0) (hu : Epi (u ≫ C.homologyπ 0))
    (p : N ⟶ C.X (-1)) (d : N ⟶ B)
    (sq : IsPullback p d (C.d (-1) 0) (u ≫ C.iCycles 0)) :
    ∃ f : (cochainDoubleFunctor A (-1)).obj (Arrow.mk d) ⟶ C, QuasiIso f ∧
      f.f (-1) = eqToHom (cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk d)) ≫ p ∧
      f.f 0 = eqToHom (cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk d)) ≫ u ≫ C.iCycles 0 := by
  let r : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
  have ne : (-1 : ℤ) ≠ 0 := by decide
  let D := double d r
  let a := doubleXIso₀ d r
  let b := doubleXIso₁ d r ne
  have hd : D.d (-1) 0 = a.hom ≫ d ≫ b.inv := double_d d r ne
  have hzD (i : ℤ) (h : i ≠ -1) (h' : i ≠ 0) : IsZero (D.X i) := isZero_double_X d r i h h'
  let f : D ⟶ C := mkHomFromDouble r ne p (u ≫ C.iCycles 0) sq.w
    (fun k _ => by rw [Category.assoc, iCycles_d, comp_zero])
  have hf : f.f (-1) = a.hom ≫ p := mkHomFromDouble_f₀ _ _ _ _ _ _
  have hg : f.f 0 = b.hom ≫ u ≫ C.iCycles 0 := mkHomFromDouble_f₁ _ _ _ _ _ _
  refine ⟨f, ?_, hf, hg⟩
  change QuasiIso f
  rw [quasiIso_iff]
  intro i
  by_cases hi : i = -1
  · subst i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have : Mono (homologyMap f (-1)) := by
      rw [mono_homologyMap_iff_up_to_refinements f (-2) (-1) 0 (by simp) (by simp)]
      intro T x hx y hy
      have h₁ : (x ≫ a.hom) ≫ p = 0 := by
        rw [Category.assoc, ← hf, hy, (C.isZero_of_isStrictlyGE (-1) (-2) (by decide)).eq_of_tgt y 0, zero_comp]
      have h₂ : (x ≫ a.hom) ≫ d = 0 := by
        rw [← cancel_mono b.inv, Category.assoc, Category.assoc, ← hd, hx, zero_comp]
      have h : x ≫ a.hom = 0 := sq.hom_ext (by rw [h₁, zero_comp]) (by rw [h₂, zero_comp])
      refine ⟨T, 𝟙 _, inferInstance, 0, ?_⟩
      rw [Category.id_comp, zero_comp, ← cancel_mono a.hom, h, zero_comp]
    have : Epi (homologyMap f (-1)) := by
      rw [epi_homologyMap_iff_up_to_refinements f (-2) (-1) 0 (by simp) (by simp)]
      intro T y hy
      let z := sq.lift y 0 (by rw [hy, zero_comp])
      have h₁ : z ≫ p = y := sq.lift_fst _ _ _
      have h₂ : z ≫ d = 0 := sq.lift_snd _ _ _
      refine ⟨T, 𝟙 _, inferInstance, z ≫ a.inv, ?_, 0, ?_⟩
      · rw [hd, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, h₂, zero_comp]
      · rw [hf, Category.assoc, Iso.inv_hom_id_assoc, h₁, zero_comp, add_zero, Category.id_comp]
    exact isIso_of_mono_of_epi _
  by_cases hj : i = 0
  · subst i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have : Mono (homologyMap f 0) := by
      rw [mono_homologyMap_iff_up_to_refinements f (-1) 0 1 (by simp) (by simp)]
      intro T x _ y hy
      let z := sq.lift y (x ≫ b.hom) (by rw [← hy, hg, Category.assoc])
      have h : z ≫ d = x ≫ b.hom := sq.lift_snd _ _ _
      refine ⟨T, 𝟙 _, inferInstance, z ≫ a.inv, ?_⟩
      rw [Category.id_comp, hd, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, h,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have : Epi (homologyMap f 0) := by
      let z := D.liftCycles b.inv 1 (by simp) ((hzD 1 (by decide) (by decide)).eq_of_tgt _ _)
      have h : z ≫ cyclesMap f 0 = u := by
        rw [← cancel_mono (C.iCycles 0), Category.assoc, cyclesMap_i, ← Category.assoc,
          show z ≫ D.iCycles 0 = b.inv from D.liftCycles_i _ _ _ _, hg, Iso.inv_hom_id_assoc]
      apply epi_of_epi_fac (f := z ≫ D.homologyπ 0) (h := u ≫ C.homologyπ 0)
      rw [Category.assoc, homologyπ_naturality, ← Category.assoc, h]
    exact isIso_of_mono_of_epi _
  exact (quasiIsoAt_iff_exactAt f i (.of_isZero (hzD i hi hj))).2
    ((C.exactAt_iff_isZero_homology i).2 (hz i hi hj))

end HodgeAtoms
