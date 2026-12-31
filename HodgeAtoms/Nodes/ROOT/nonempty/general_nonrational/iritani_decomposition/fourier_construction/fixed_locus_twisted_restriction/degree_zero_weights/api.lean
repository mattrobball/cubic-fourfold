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
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.equivariant_cokernel
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.degree_zero_square.api

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.splitTorus_derivedWeightDecomposition
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj

namespace HodgeAtoms

universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false


/-- Isomorphic endomorphisms have isomorphic images. -/
theorem bigJFixed_weight_image_iso {A : Type*} [Category* A] [Abelian A]
    {X Y : A} (i : X ≅ Y) (f : X ⟶ X) (g : Y ⟶ Y)
    (h : i.hom ≫ g = f ≫ i.hom) : Nonempty (Limits.image f ≅ Limits.image g) :=
  ⟨Limits.im.mapIso (Arrow.isoMk (f := Arrow.mk f) (g := Arrow.mk g) i i h)⟩

set_option cleanup.letToHave false
seal DerivedCategory.Q in
/-- An equivariant augmentation to a module in degree zero intertwines every
derived character projector on degree-zero homology with the ordinary projector. -/
theorem bigJFixed_degree_zero_weights {S : Scheme.{u}} (r : ℕ)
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
      (n : DmStackModuleLinearization S T.X hY act hP hT N)
      (qn : SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor)) N)
      (φ : K ⟶ dmDegreeZero N),
      (dmStackDerivedPullback p hY hP).map φ ≫ dmDegreeZeroPullback p hY hP N ≫
          (DerivedCategory.singleFunctor _ 0).map n.lin.hom =
        desc.descentIso.hom ≫ (dmStackDerivedPullback act.smul hY hP).map φ ≫
          dmDegreeZeroPullback act.smul hY hP N →
      let e := H.map φ ≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app N
      ∀ χ : TauCeti.SplitTorus.characterGroup (Fin r),
        e ≫ moduleWeightProjector r Y hY N qn n χ =
          H.map (derivedWeightProjector r Y hY K desc χ) ≫ e := by
  intro T Z hP hT act p H K desc N n qn φ hs e χ
  have compat := (splitTorus_derivedWeightDecomposition r Y hY).2.2.2.1 K desc
  obtain ⟨qc, l, hl, hp⟩ := compat
  have he := (hl 0).degreeZero_square φ n.lin.hom hs
  rw [show H.map (derivedWeightProjector r Y hY K desc χ) = _ from hp 0 χ]
  exact (splitTorus_moduleWeightProjectors r Y hY).2.2.1 (qc 0) qn (l 0) n e
    ((isEquivariantModuleHom_iff r Y hY (l 0) n e).mpr he) χ

end HodgeAtoms
