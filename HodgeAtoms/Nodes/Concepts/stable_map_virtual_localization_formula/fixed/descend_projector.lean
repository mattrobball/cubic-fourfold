module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.degree_zero_compat
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cohomology.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.degree_zero_projector.api

/-!
# The weight-zero projector on a restricted complex and the restricted differentials

Let a stack `Y` with trivial torus action map to `X`, and let `K` be a complex on `X` with a map to the
differentials of `X` compatible with descent. If this map identifies `H⁰` of the restriction of `K`
with the restricted differentials, a map onto their moving part is killed by the projector to the
trivial character.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- For a descent of the restricted complex and a linearization of the restricted differentials,
both restricted along the same squares, a map identifying its source with the moving part of the
restricted differentials is killed by the weight-zero projector. -/
theorem DifferentialsDescend.moving_comp_projector {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let Z := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let hP := groupSchemeActionProduct_isDeligneMumford T Z hY
    let hT := groupSchemeActionTriple_isDeligneMumford T Z hY
    let act := trivialDmStackGroupAction T Y
    let p' : StackInGroupoids.Hom (groupSchemeActionProduct T.X Z).X Z.X :=
      groupSchemeActionProjectionPseudofunctor T.X Z
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules Z.X) 0
    let ε := DerivedCategory.singleFunctorCompHomologyFunctorIso (DifferentialStackModules Z.X) 0
    let O := ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor)
    ∀ {X TX B : StackInGroupoids.{u}}
      {hX : IsDeligneMumford X} {hTX : IsDeligneMumford TX} {hB : IsDeligneMumford B}
      (i : StackInGroupoids.Hom Z.X X)
      (h : StackInGroupoids.Hom (groupSchemeActionProduct T.X Z).X TX)
      {p a : StackInGroupoids.Hom TX X}
      (before : Cell((groupSchemeActionProduct T.X Z).X, X; p'.vcomp i, h.vcomp p))
      (after : Cell((groupSchemeActionProduct T.X Z).X, X; act.smul.vcomp i, h.vcomp a))
      {t : StackInGroupoids.Hom X (schemeStack S)} {t' : StackInGroupoids.Hom TX B}
      {K : DerivedCategory (DifferentialStackModules X)}
      {κ : K ⟶ dmDegreeZero (dmBaseDifferentials hX t)}
      {δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K}
      (_ : DifferentialsDescend hX hTX hB p a t t' κ δ)
      (desc : EquivariantActionGroupoidDescent S T.X hY act
        ((dmStackDerivedPullback i hX hY).obj K) hP (smallEtaleHasDerivedCategory _)
        hT (smallEtaleHasDerivedCategory _))
      (_ : desc.descentIso =
        fixedObstructionDescentIso i h p a p' act.smul before after hX hY hTX hP K δ)
      (n : DmStackModuleLinearization S T.X hY act hP hT
        ((dmModulePullback i hX hY).obj (dmBaseDifferentials hX t)))
      (_ : CorrespondsOnDifferentials hY hX hP hTX hB i h p a p' act.smul before after t t' n.lin.hom)
      (qn : SheafOfModules.isQuasicoherent O
        ((dmModulePullback i hX hY).obj (dmBaseDifferentials hX t)))
      {M : DifferentialStackModules Z.X}
      (d : M ⟶ (dmModulePullback i hX hY).obj (dmBaseDifferentials hX t))
      (u : M ≅ moduleMovingSubsheaf r Y hY _ qn n)
      (_ : u.hom ≫ moduleMovingSubsheafInclusion r Y hY _ qn n = d)
      (w : H.obj ((dmStackDerivedPullback i hX hY).obj K) ≅
        (dmModulePullback i hX hY).obj (dmBaseDifferentials hX t))
      (_ : w.hom = H.map ((dmStackDerivedPullback i hX hY).map κ ≫
        dmDegreeZeroPullback i hX hY _) ≫ ε.hom.app _),
      d ≫ w.inv ≫ H.map (derivedWeightProjector r Y hY _ desc 1) = 0 := by
  intro T Z hP hT act p' H ε O X TX B hX hTX hB i h p a before after t t' K κ δ hκ desc hdesc n hn
    qn M d u hu w hw
  have e := hκ.restrict hn
  rw [← hdesc] at e
  exact DerivedWeightCohomologyCompat.moving_comp_projector r Y hY desc
    (derivedWeight_cohomology r Y hY desc) n qn d u hu _ w hw e

end HodgeAtoms
