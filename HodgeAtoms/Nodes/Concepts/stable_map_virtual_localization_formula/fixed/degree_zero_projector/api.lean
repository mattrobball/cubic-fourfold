module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.moving_retraction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.degree_zero_square.api

/-!
# The weight-zero projector and a map which is moving in degree zero

If `H⁰` of a complex with descent data is identified equivariantly with a module `N`, a map to `N`
which identifies its source with the moving part of `N` is killed by the weight-zero projector.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Let `φ : K ⟶ N[0]` be compatible with the descent data of `K` and a linearization of `N`, and an
isomorphism on `H⁰`. A map `d` identifying its source with the moving part of `N` is killed by the
derived projector to the trivial character on `H⁰(K)`. -/
theorem DerivedWeightCohomologyCompat.moving_comp_projector {S : Scheme.{u}} (r : ℕ)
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
    let s := DerivedCategory.singleFunctorCompHomologyFunctorIso (DifferentialStackModules Z.X) 0
    let O := ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor)
    ∀ {K : DerivedCategory.{u + 1} (DifferentialStackModules Z.X)}
      (desc : EquivariantActionGroupoidDescent S T.X hY act K hP (smallEtaleHasDerivedCategory _)
        hT (smallEtaleHasDerivedCategory _)),
      DerivedWeightCohomologyCompat r Y hY K desc →
        ∀ {M N : DifferentialStackModules Z.X}
          (n : DmStackModuleLinearization S T.X hY act hP hT N)
          (qn : SheafOfModules.isQuasicoherent O N)
          (d : M ⟶ N) (u : M ≅ moduleMovingSubsheaf r Y hY N qn n),
          u.hom ≫ moduleMovingSubsheafInclusion r Y hY N qn n = d →
          ∀ (φ : K ⟶ dmDegreeZero N) (w : H.obj K ≅ N),
            w.hom = H.map φ ≫ s.hom.app N →
            (dmStackDerivedPullback p hY hP).map φ ≫ dmDegreeZeroPullback p hY hP N ≫
                (DerivedCategory.singleFunctor _ 0).map n.lin.hom =
              desc.descentIso.hom ≫ (dmStackDerivedPullback act.smul hY hP).map φ ≫
                dmDegreeZeroPullback act.smul hY hP N →
            d ≫ w.inv ≫ H.map (derivedWeightProjector r Y hY K desc 1) = 0 := by
  intro T Z hP hT act p H s O K desc compat M N n qn d u hu φ w hw hs
  obtain ⟨qc, l, hl, hp⟩ := compat
  have he := (hl 0).degreeZero_square φ n.lin.hom hs
  have hn := (splitTorus_moduleWeightProjectors r Y hY).2.2.1 (qc 0) qn (l 0) n
    (H.map φ ≫ s.hom.app N) ((isEquivariantModuleHom_iff r Y hY (l 0) n _).mpr he) 1
  rw [← hw] at hn
  have hd := (movingSubsheaf_retraction r Y hY N qn n d u hu).1
  rw [← cancel_mono w.hom, Limits.zero_comp, Category.assoc, Category.assoc, hp 0 1, ← hn,
    Iso.inv_hom_id_assoc]
  exact hd

end HodgeAtoms
