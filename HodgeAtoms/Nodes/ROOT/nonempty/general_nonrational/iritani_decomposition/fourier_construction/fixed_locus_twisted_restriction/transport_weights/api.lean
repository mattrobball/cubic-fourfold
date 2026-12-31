module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.SplitTorusWeightSummandsObjData
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.EquivariantVectorBundlePresentation
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.degree_zero_square.api

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.splitTorus_derivedWeightDecomposition
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.degree_zero_weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.module_transport
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj

namespace HodgeAtoms

universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false


set_option cleanup.letToHave false
seal DerivedCategory.Q in
/-- An equivariant augmentation invertible on degree zero equips the target
with the prescribed linearization and identifies all projector images. -/
theorem bigJFixed_transport_weights {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let Z := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let hP := groupSchemeActionProduct_isDeligneMumford T Z hY
    let hT := groupSchemeActionTriple_isDeligneMumford T Z hY
    let act := trivialDmStackGroupAction T Y
    let p : StackInGroupoids.Hom (groupSchemeActionProduct T.X Z).X Z.X :=
      groupSchemeActionProjectionPseudofunctor T.X Z
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules Z.X) 0
    ∀ {K : DerivedCategory.{u + 1} (DifferentialStackModules Z.X)}
      (desc : EquivariantActionGroupoidDescent S T.X hY act K hP (smallEtaleHasDerivedCategory _)
        hT (smallEtaleHasDerivedCategory _))
      {N : DifferentialStackModules Z.X}
      (β : (dmModulePullback p hY hP).obj N ≅ (dmModulePullback act.smul hY hP).obj N)
      (φ : K ⟶ dmDegreeZero N), IsIso (H.map φ) →
      (dmStackDerivedPullback p hY hP).map φ ≫ dmDegreeZeroPullback p hY hP N ≫
          (DerivedCategory.singleFunctor _ 0).map β.hom =
        desc.descentIso.hom ≫ (dmStackDerivedPullback act.smul hY hP).map φ ≫
          dmDegreeZeroPullback act.smul hY hP N →
      ∃ (n : DmStackModuleLinearization S T.X hY act hP hT N)
        (qn : SheafOfModules.isQuasicoherent
          (ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor)) N),
        n.lin = β ∧ ∀ χ : TauCeti.SplitTorus.characterGroup (Fin r),
          Nonempty (Limits.image (H.map (derivedWeightProjector r Y hY K desc χ)) ≅
            Limits.image (moduleWeightProjector r Y hY N qn n χ)) := by
  intro T Z hP hT act p H K desc N β φ hφ hs
  obtain ⟨qc, l, hl, hp⟩ := (splitTorus_derivedWeightDecomposition r Y hY).2.2.2.1 K desc
  let e := asIso (H.map φ) ≪≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app N
  let P := dmModulePullback p hY hP
  let A := dmModulePullback act.smul hY hP
  have he : P.map e.hom ≫ β.hom = (l 0).lin.hom ≫ A.map e.hom :=
    (hl 0).degreeZero_square φ β.hom hs
  exact bigJFixed_module_transport r Y hY (qc 0) (l 0)
    (fun χ => H.map (derivedWeightProjector r Y hY K desc χ)) (hp 0) e β he

end HodgeAtoms
