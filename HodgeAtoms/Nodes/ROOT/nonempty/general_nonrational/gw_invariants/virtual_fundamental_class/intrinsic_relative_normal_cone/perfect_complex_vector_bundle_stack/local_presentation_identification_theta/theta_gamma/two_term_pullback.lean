module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.cochainComparison_isIso_of_flat_kflat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.single_mate_flat
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import TauCeti.Algebra.Homology.Monoidal.KFlat.Basic

public noncomputable section

open CategoryTheory Limits CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe w

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

attribute [local instance] _root_.Child1

/-- The derived-to-degreewise pullback comparison is invertible on a two-term complex of
finite locally free modules. -/
theorem isIso_pullbackCochainComparison_twoTerm_of_finiteLocallyFree
    {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (φ : RingedToposMorphism R S) (n : ℤ) (f : Arrow (SheafOfModules.{w} (ringCatSheaf R)))
    (hl : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) f.left)
    (hr : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) f.right) :
    IsIso ((ringedToposPullbackCochainComparison R S φ).app
      ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf R)) n).obj f)) := by
  let X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ :=
    (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf R)) n).obj f
  have hz : ∀ i : ℤ, i ≠ n → i ≠ n + 1 → IsZero (X.X i) := fun i h₁ h₂ =>
    HomologicalComplex.isZero_double_X _
      (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl) i h₁ h₂
  have hflat : ∀ i : ℤ, Flat.{w} R (X.X i) := by
    intro i
    by_cases h₁ : i = n
    · subst h₁
      rw [show X.X i = f.left from cochainDoubleFunctor_obj_X_left i f]
      exact Sheaf.isFiniteLocallyFree_flat R _ hl
    · by_cases h₂ : i = n + 1
      · subst h₂
        rw [show X.X (n + 1) = f.right from cochainDoubleFunctor_obj_X_right n f]
        exact Sheaf.isFiniteLocallyFree_flat R _ hr
      · exact Sheaf.isZero_flat R _ (hz i h₁ h₂)
  haveI : X.IsStrictlyGE n := (CochainComplex.isStrictlyGE_iff X n).2 fun i hi =>
    hz i (by omega) (by omega)
  haveI : X.IsStrictlyLE (n + 1) := (CochainComplex.isStrictlyLE_iff X (n + 1)).2 fun i hi =>
    hz i (by omega) (by omega)
  haveI := fun i => (hflat i).1
  haveI := fun i => (hflat i).2
  exact Sheaf.cochainComparison_isIso_of_flat_kflat R S φ X hflat
    (CochainComplex.isKFlat_of_bounded_flat X n (n + 1))

/-- The same comparison at the two-term complex of a functor `G` whose values are finite locally
free. The functor is a variable, so that using the lemma never unfolds it. -/
theorem isIso_pullbackCochainComparison_mapArrow_of_finiteLocallyFree
    {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (φ : RingedToposMorphism R S) (n : ℤ) {E : Type*} [Category* E]
    (G : E ⥤ SheafOfModules.{w} (ringCatSheaf R))
    (h : ∀ M : E, SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (G.obj M)) (P : Arrow E) :
    IsIso ((ringedToposPullbackCochainComparison R S φ).app
      ((G.mapArrow ⋙ cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf R)) n).obj P)) :=
  isIso_pullbackCochainComparison_twoTerm_of_finiteLocallyFree φ n (G.mapArrow.obj P)
    (h P.left) (h P.right)

end HodgeAtoms
