module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_affine_restrictions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.etale_exact
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposPullbackLowerShriek

open CategoryTheory Pretriangulated AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v w

public section

/-- The possible corrections to a degree-one class form a coset modulo
the maps to the middle coefficient object. -/
theorem singleTriangle_correction_iff {C : Type u} [Category.{v} C] [Abelian C]
    [HasDerivedCategory.{w} C] {M : ShortComplex C} (h : M.ShortExact)
    (L : DerivedCategory.{w} C)
    (ξ η : L ⟶ ((DerivedCategory.singleFunctor C 0).obj M.X₁)⟦(1 : ℤ)⟧) :
    let J := DerivedCategory.singleFunctor C 0
    ξ ≫ (J.map M.f)⟦(1 : ℤ)⟧' = η ≫ (J.map M.f)⟦(1 : ℤ)⟧' ↔
    ∃ d : L ⟶ J.obj M.X₃, ξ - η = d ≫ h.singleδ ∧
      ∀ d' : L ⟶ J.obj M.X₃, ξ - η = d' ≫ h.singleδ ↔
        ∃ m : L ⟶ J.obj M.X₂, d' - d = m ≫ J.map M.g := by
  intro J
  have h23 : J.map M.g ≫ h.singleδ = 0 :=
    comp_distTriang_mor_zero₂₃ _ h.singleTriangle_distinguished
  have h31 : h.singleδ ≫ (J.map M.f)⟦(1 : ℤ)⟧' = 0 :=
    comp_distTriang_mor_zero₃₁ _ h.singleTriangle_distinguished
  rw [← sub_eq_zero, ← Preadditive.sub_comp]
  constructor
  · intro he
    obtain ⟨d,hd⟩ := Triangle.coyoneda_exact₁ _ h.singleTriangle_distinguished (ξ - η) he
    change L ⟶ J.obj M.X₃ at d
    change ξ - η = d ≫ h.singleδ at hd
    refine ⟨d,hd,?_⟩
    intro d'
    have hw : ξ - η = d' ≫ h.singleδ ↔ (d' - d) ≫ h.singleδ = 0 := by
      rw [Preadditive.sub_comp, sub_eq_zero, hd]
      exact eq_comm
    rw [hw]
    constructor
    · exact Triangle.coyoneda_exact₃ _ h.singleTriangle_distinguished (d' - d)
    · rintro ⟨m,hm⟩
      rw [hm, Category.assoc, h23, Limits.comp_zero]
  · rintro ⟨d,hd,-⟩
    rw [hd, Category.assoc, h31, Limits.comp_zero]

/-- Short exact sequences of modules stay exact in the coefficient category
of the relative cotangent complex after both étale association and scalar restriction. -/
theorem affineObstruction_coefficients_shortExact
    (R : CommRingCat.{u}) (U : Scheme.{u}) (eU : U ≅ Spec R)
    {M : ShortComplex (ModuleCat.{u} R)} (hM : M.ShortExact) :
    letI := etaleAssociatedModuleFunctor_preservesZeroMorphisms.{u,u} R U eU
    ((M.map (etaleAssociatedModuleFunctor.{u,u} R U eU)).map
      (SheafOfModules.restrictScalars (structureSheafComparison (schemeStack U)).hom)).ShortExact := by
  have := etaleAssociatedModuleFunctor_preservesZeroMorphisms.{u,u} R U eU
  let F := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison (schemeStack U)).hom
  have : F.IsEquivalence := Stacks.SheafOfModules.isEquivalence_restrictScalars _
  exact (etaleAssociatedModuleFunctor_preserves_shortExact R U eU hM).map_of_exact F

end
end HodgeAtoms.Stack
