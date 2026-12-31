module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.base_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.target_differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf CategoryTheory.Limits MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

theorem isFiniteLocallyFree_pullback_sheafDifferentialPair
    (Y : SmoothProjectiveComplexVariety)
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (F : StackInGroupoids.Hom X (schemeStack Y.scheme)) :
    let Ω : Mod[schemeStack Y.scheme] :=
      (sheafDifferentialPair
        (E[schemeStackMap Y.structureMap, DM[Spec (.of ℂ)], DM[Y.scheme]]).structureMap).1
    let P := modulePullback.{1} (Ring[schemeStack Y.scheme]) (Ring[X]) E[F, DM[Y.scheme], hX]
    let T : Mod[X] := P.obj ((ihom Ω).obj (𝟙_ (Mod[schemeStack Y.scheme])))
    let T' : Mod[X] := (ihom T).obj (𝟙_ (Mod[X]))
    SheafOfModules.isFiniteLocallyFree (Oet[X]) (P.obj Ω) ∧
    SheafOfModules.isFiniteLocallyFree (Oet[X]) T ∧
    _root_.Flat.{1} (Ring[X]) T ∧
    SheafOfModules.isFiniteLocallyFree (Oet[X]) T' ∧
    _root_.Flat.{1} (Ring[X]) T' := by
  intro Ω P T T'
  have : HasPullbacks (AlgebraicSpaceEtaleObject (schemeStack Y.scheme).toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  have : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  have hΩ : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) Ω :=
    etaleNodalTargetDifferentials_isFiniteLocallyFree Y.structureMap DM[Y.scheme] DM[Spec (.of ℂ)]
  have : Ω.IsLocallyFree := hΩ.1
  have : Ω.IsFinitePresentation := hΩ.2
  have hT : SheafOfModules.isFiniteLocallyFree (Oet[X]) T :=
    isFiniteLocallyFree_modulePullback_of_isFiniteLocallyFree
      (Ring[schemeStack Y.scheme]) (Ring[X]) E[F, DM[Y.scheme], hX]
      (SheafOfModules.isFiniteLocallyFree_ihom_unit Ω)
  have : T.IsLocallyFree := hT.1
  have : T.IsFinitePresentation := hT.2
  have hT' : SheafOfModules.isFiniteLocallyFree (Oet[X]) T' :=
    SheafOfModules.isFiniteLocallyFree_ihom_unit T
  exact ⟨isFiniteLocallyFree_modulePullback_of_isFiniteLocallyFree
    (Ring[schemeStack Y.scheme]) (Ring[X]) E[F, DM[Y.scheme], hX] hΩ,
    hT, isFiniteLocallyFree_flat (Ring[X]) T hT, hT', isFiniteLocallyFree_flat (Ring[X]) T' hT'⟩

end HodgeAtoms.Stack
