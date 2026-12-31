module

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.double_to_map_complex_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import TauCeti.Algebra.Homology.HomologicalComplex.Double

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]
variable {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}

/-- The defining equation of `EquivariantTwoTermLinearization.PresentationSquare`. -/
theorem EquivariantTwoTermLinearization.PresentationSquare_iff
    (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    {action : DmStackGroupAction (S := S) (G := G) X toBase}
    {E : DerivedCategory (DifferentialStackModules X)}
    {pres : GlobalTwoTermPresentation X hX E}
    {hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X}
    {hTriple : IsDeligneMumford (tripDom (G := G) toBase)}
    (linearization : EquivariantTwoTermLinearization S G hX action E pres hProd)
    (hDerivedProd : HasDerivedCategory.{u + 1}
      (DifferentialStackModules (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X))
    {hDerivedTriple : HasDerivedCategory.{u + 1} (DifferentialStackModules (tripDom (G := G) toBase))}
    (descent : EquivariantActionGroupoidDescent S G hX action E hProd hDerivedProd
      hTriple hDerivedTriple) :
    EquivariantTwoTermLinearization.PresentationSquare S G hX linearization hDerivedProd descent ↔
      (letI := hDerivedProd
       let P := (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X
       let RX := structureSheafCommRing X.toSchPseudofunctor
       let RP := structureSheafCommRing P.toSchPseudofunctor
       let p := (HodgeAtoms.Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩ : StackInGroupoids.Hom _ X)
       let pTopos := inducedEtaleRingedToposMorphism p hX hProd
       let aTopos := inducedEtaleRingedToposMorphism action.smul hX hProd
       let F := Sheaf.modulePullback RX RP pTopos
       let A := Sheaf.modulePullback RX RP aTopos
       letI : F.Additive := by
         obtain ⟨h, _⟩ := Sheaf.modulePullback_preserves_kflat_and_quasi_iso RX RP pTopos
         exact h
       letI : A.Additive := by
         obtain ⟨h, _⟩ := Sheaf.modulePullback_preserves_kflat_and_quasi_iso RX RP aTopos
         exact h
       let d := Arrow.mk pres.differential
       let K := (cochainDoubleFunctor (DifferentialStackModules X) (-1)).obj d
       let step : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
       let distinct : (-1 : ℤ) ≠ 0 := by decide
       letI := doubleToMapComplexIsIso F pres.differential step distinct
       letI := doubleToMapComplexIsIso A pres.differential step distinct
       let eP := asIso (HomologicalComplex.doubleToMapHomologicalComplex F pres.differential step distinct)
       let eA := asIso (HomologicalComplex.doubleToMapHomologicalComplex A pres.differential step distinct)
       let arrowIso : F.mapArrow.obj d ≅ A.mapArrow.obj d := by
         with_unfolding_all
           exact EquivariantTwoTermLinearization.pullbackArrowIso S G hX linearization
       let chainIso := eP.symm ≪≫
         (cochainDoubleFunctor (DifferentialStackModules P) (-1)).mapIso arrowIso ≪≫ eA
       let cP := (Sheaf.ringedToposPullbackCochainComparison RX RP pTopos).app K
       let cA := (Sheaf.ringedToposPullbackCochainComparison RX RP aTopos).app K
       let LP := Sheaf.ringedToposTotalLeftPullback RX RP pTopos
       let LA := Sheaf.ringedToposTotalLeftPullback RX RP aTopos
       let desc : LP.obj E ⟶ LA.obj E := by
         dsimp only [LP, LA, pTopos, aTopos, p, RX, RP, P]
         exact descent.descentIso.hom
       let fromPresentation : LP.obj (DerivedCategory.Q.obj K) ⟶ LP.obj E := LP.map pres.iso.hom
       let toPresentation : LA.obj E ⟶ LA.obj (DerivedCategory.Q.obj K) := LA.map pres.iso.inv
       fromPresentation ≫ desc ≫ toPresentation ≫ cA =
         cP ≫ (DerivedCategory.Q (C := DifferentialStackModules P)).map chainIso.hom) := by
  rfl

end HodgeAtoms
