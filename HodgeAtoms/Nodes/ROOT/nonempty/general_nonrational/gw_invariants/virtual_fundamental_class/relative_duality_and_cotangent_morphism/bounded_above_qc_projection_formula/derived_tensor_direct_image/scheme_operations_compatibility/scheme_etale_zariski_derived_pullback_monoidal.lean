module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_composition_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_two_morphism_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
attribute [local instance] _root_.Child1

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] flatCochainLocalization flatKFlatCochainPullbackMonoidal
  totalLeftPullbackFlatKFlatLifting

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation:max "L(" m ")" => ringedToposTotalLeftPullback _ _ m

/-- For any scheme morphism, the change-of-topology comparison of its two composite derived pullbacks is a monoidal natural isomorphism for the induced composite structures from the four strong symmetric monoidal pullbacks. -/
@[blueprint "scheme_etale_zariski_derived_pullback_monoidal"]
theorem schemeEtaleZariskiDerivedPullback_monoidal {X S : Scheme.{u}} (f : X ⟶ S) :
    let hX : IsDeligneMumford (schemeStack X) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hS : IsDeligneMumford (schemeStack S) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let fZ := zariskiLiftedRingedToposMorphism.{u,u + 1} f
    let fE := inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX
    let εX := etaleZariskiRingedToposMorphism X
    let εS := etaleZariskiRingedToposMorphism S
    letI : L(fZ).Braided := pullback_symmetric_monoidal _ _ fZ
    letI : L(fE).Braided := pullback_symmetric_monoidal _ _ fE
    letI : L(εX).Braided := pullback_symmetric_monoidal _ _ εX
    letI : L(εS).Braided := pullback_symmetric_monoidal _ _ εS
    NatTrans.IsMonoidal (schemeEtaleZariskiDerivedPullbackComparison f).hom := by
  intro hX hS fZ fE εX εS
  letI : L(fZ).LaxMonoidal := (pullback_symmetric_monoidal _ _ fZ).toLaxMonoidal
  letI : L(fE).LaxMonoidal := (pullback_symmetric_monoidal _ _ fE).toLaxMonoidal
  letI : L(εX).LaxMonoidal := (pullback_symmetric_monoidal _ _ εX).toLaxMonoidal
  letI : L(εS).LaxMonoidal := (pullback_symmetric_monoidal _ _ εS).toLaxMonoidal
  letI : (L(fZ) ⋙ L(εX)).LaxMonoidal :=
    Functor.LaxMonoidal.comp (F := L(fZ)) (G := L(εX))
  letI : (L(εS) ⋙ L(fE)).LaxMonoidal :=
    Functor.LaxMonoidal.comp (F := L(εS)) (G := L(fE))
  letI : L(RingedToposMorphism.comp fZ εX).LaxMonoidal :=
    (pullback_symmetric_monoidal _ _ (RingedToposMorphism.comp fZ εX)).toLaxMonoidal
  letI : L(RingedToposMorphism.comp εS fE).LaxMonoidal :=
    (pullback_symmetric_monoidal _ _ (RingedToposMorphism.comp εS fE)).toLaxMonoidal
  let a : RingedToposMorphism.Iso (RingedToposMorphism.comp fZ εX)
      (RingedToposMorphism.comp εS fE) := (schemeEtaleZariskiRingedSquare f).choose
  letI : (modulePullback _ _ fZ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ fZ).choose
  letI : (modulePullback _ _ fE).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ fE).choose
  letI : (modulePullback _ _ εX).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ εX).choose
  letI : (modulePullback _ _ εS).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ εS).choose
  letI : (modulePullback _ _ (RingedToposMorphism.comp fZ εX)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp fZ εX)).choose
  letI : (modulePullback _ _ (RingedToposMorphism.comp εS fE)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp εS fE)).choose
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ fZ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ fZ).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ fE).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ fE).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ εX).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ εX).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ εS).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ εS).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ (RingedToposMorphism.comp fZ εX)).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp fZ εX)).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ (RingedToposMorphism.comp εS fE)).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp εS fE)).choose_spec.2
  let α := totalPullbackCompositionComparison fZ εX
  let β := totalPullbackTwoMorphismComparison.{u + 1} a
  let γ := totalPullbackCompositionComparison εS fE
  have hα := totalPullbackCompositionComparison_monoidal_naturality fZ εX
  have hαinv :=
    @CategoryTheory.Iso.instIsMonoidalInvFunctor _ _ _ _ _ _ _ _
      (pullback_symmetric_monoidal _ _ (RingedToposMorphism.comp fZ εX)).toLaxMonoidal
      (Functor.LaxMonoidal.comp (F := L(fZ)) (G := L(εX))) α hα
  have hβ := totalPullbackTwoMorphismComparison_monoidal_naturality a
  have hγ := totalPullbackCompositionComparison_monoidal_naturality εS fE
  have h12 :=
    @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ α.inv
      (Functor.LaxMonoidal.comp (F := L(fZ)) (G := L(εX)))
      (pullback_symmetric_monoidal _ _ (RingedToposMorphism.comp fZ εX)).toLaxMonoidal
      (pullback_symmetric_monoidal _ _ (RingedToposMorphism.comp εS fE)).toLaxMonoidal
      β.hom hαinv hβ
  have h123 :=
    @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ (α.inv ≫ β.hom)
      (Functor.LaxMonoidal.comp (F := L(fZ)) (G := L(εX)))
      (pullback_symmetric_monoidal _ _ (RingedToposMorphism.comp εS fE)).toLaxMonoidal
      (Functor.LaxMonoidal.comp (F := L(εS)) (G := L(fE)))
      γ.hom h12 hγ
  simpa [schemeEtaleZariskiDerivedPullbackComparison, α, β, γ] using h123

end HodgeAtoms.SchemeEtaleZariski
