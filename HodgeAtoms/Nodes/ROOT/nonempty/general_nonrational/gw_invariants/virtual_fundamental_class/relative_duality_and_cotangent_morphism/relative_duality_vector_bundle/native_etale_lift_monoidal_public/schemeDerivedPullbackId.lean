module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_resolution
public import HodgeAtoms.Nodes.«def».SchemeModulePullbackDerivation
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.SuccPred.Int
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
public import TauCeti.Algebra.Homology.Monoidal.Braiding
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1










/-- The canonical identity comparison for native derived scheme pullback on `T`,
constructed directly from `Scheme.Modules.pullbackId T` via uniqueness of left derived functors. -/
def schemeDerivedPullbackId (T : Scheme.{u}) :
    letI := (Scheme.Modules.hasAbsoluteLeftDerivedPullback (𝟙 T)).choose
    Functor.totalLeftDerived
      (Functor.mapHomologicalComplex (Scheme.Modules.pullback (𝟙 T)) (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q)
      DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) ≅
      𝟭 (DerivedCategory T.Modules) := by
  letI := (Scheme.Modules.hasAbsoluteLeftDerivedPullback (𝟙 T)).choose
  let F := Functor.mapHomologicalComplex (Scheme.Modules.pullback (𝟙 T)) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q
  let hIso : 𝟭 (CochainComplex T.Modules ℤ) ≅
      Functor.mapHomologicalComplex (Scheme.Modules.pullback (𝟙 T)) (ComplexShape.up ℤ) :=
    NatIso.ofComponents
      (fun K => HomologicalComplex.Hom.isoOfComponents
        (fun i => (Scheme.Modules.pullbackId T).symm.app (K.X i))
        (fun i j _ => ((Scheme.Modules.pullbackId T).symm.hom.naturality (K.d i j)).symm))
      (fun {K L} f => HomologicalComplex.hom_ext _ _ fun i =>
        (Scheme.Modules.pullbackId T).symm.hom.naturality (f.f i))
  let e : DerivedCategory.Q ⋙ 𝟭 (DerivedCategory T.Modules) ≅ F :=
    Functor.rightUnitor DerivedCategory.Q ≪≫
      (Functor.leftUnitor DerivedCategory.Q).symm ≪≫
      Functor.isoWhiskerRight hIso DerivedCategory.Q
  haveI : (𝟭 (DerivedCategory T.Modules)).IsLeftDerivedFunctor e.hom
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (𝟭 (DerivedCategory T.Modules)) e
  exact Functor.leftDerivedUnique
    (𝟭 (DerivedCategory T.Modules))
    (Functor.totalLeftDerived F DerivedCategory.Q
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)))
    (Functor.totalLeftDerivedCounit F DerivedCategory.Q
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)))
    e.hom
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

end HodgeAtoms
