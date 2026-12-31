module
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.fixed_representative
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.double_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.affine_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.presentation_independence_affine_clause_chart_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks
variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}


open DerivedCategory

attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback
/-- On an affine chart any derived map out of the restricted two-term
resolution into a normalized conormal module in degree minus one lifts
to a map of cochain complexes. -/
theorem coneSpecialization_chartTarget (hX : IsDeligneMumford X)
    (c : RelativeConeEmbeddingChart p) [IsAffine c.U]
    {Y Y₀ : Mod(X.toSchPseudofunctor)} (d : Y ⟶ Y₀)
    (hY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Y₀)
    (K : CochainComplex Mod(X.toSchPseudofunctor) ℤ)
    (κ : double d (show (ComplexShape.up ℤ).Rel (-1) 0 by decide) ≅ K) :
  let hU : IsDeligneMumford (schemeStack c.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)
  let hP : IsDeligneMumford (schemeStack c.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.P)
  let η := inducedEtaleRingedToposMorphism c.toSource hX hU
  let F := Sheaf.modulePullback.{1} _ _ η
  let add : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ η).choose
  let R := F.mapHomologicalComplex (ComplexShape.up ℤ)
  ∀ (M : Mod((schemeStack c.U).toSchPseudofunctor))
    (I : RelativeDmCotangentPresentation (schemeStackMap c.i))
    (_closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (χ : Q.obj (R.obj K) ⟶ Q.obj ((CochainComplex.singleFunctor _ (-1)).obj M)),
    ∃ v : R.obj K ⟶ (CochainComplex.singleFunctor _ (-1)).obj M, Q.map v = χ := by
  intro hU hP η F add R M I closed χ
  let L := I.cotangentObject hU hP.isAlgebraicStack
  let H := DerivedCategory.homologyFunctor Mod((schemeStack c.U).toSchPseudofunctor) (-1)
  have he : IsIso (H.map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) :=
    isIso_homologyFunctor_map_truncGEπ_app _ le_rfl
  let e : H.obj L ≅ M :=
    asIso (H.map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) ≪≫
      H.mapIso (closed ≪≫ ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by decide)).app M) ≪≫
      (singleFunctorCompHomologyFunctorIso _ (-1)).app M
  have hM : M.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent.{1} (ringCatSheaf (structureSheafCommRing (schemeStack c.U).toSchPseudofunctor))).prop_of_iso e
      (relativeDmCotangent_cohomology_isQuasicoherent I hU hP.isAlgebraicStack (-1))
  have hf := modulePullback_isFiniteLocallyFree η Y₀ hY
  let j : double (F.map d) (show (ComplexShape.up ℤ).Rel (-1) 0 by decide) ≅ R.obj K :=
    (cochainDoubleFunctorMapComplexIso F (-1)).app (Arrow.mk d) ≪≫ R.mapIso κ
  obtain ⟨v,hv⟩ := coneSpecialization_doubleLift (F.map d)
    (coneSpecialization_affineExt c.U _ M hf hM) (Q.map j.hom ≫ χ)
  refine ⟨j.inv ≫ v, ?_⟩
  rw [Q.map_comp, hv, ← Category.assoc, ← Q.map_comp, j.inv_hom_id, Q.map_id, Category.id_comp]

end HodgeAtoms.Stack
