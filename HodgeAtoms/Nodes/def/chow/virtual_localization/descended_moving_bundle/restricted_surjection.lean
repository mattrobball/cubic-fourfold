module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.ambient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.moving_surjection

import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.unit_law.api
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.torus_cell_rigidity
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.action_product_cell
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.automorphism
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Base[" k "]" => (⟨schemeStack Pt[k], 𝟙 (schemeStack Pt[k]).toSchPseudofunctor⟩ :
  StackOver Pt[k])
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

seal DerivedCategory.Q in
/-- Restriction of descent along a fixed inclusion gives an equivariant surjection to the moving part of the restricted differentials. -/
theorem movingSurjectionOfRestriction {k : Type u} [Field k]
    {F : FppfSliceStack Pt[k]} {hf : IsSeparatedDMFiniteType (OnBase F)}
    {K : DerivedCategory (DifferentialStackModules (OnBase F).X)}
    (R : MovingTwoTermPresentation F hf K) :
    let T := splitTorusOver Pt[k] (ULift.{u} (Fin 1))
    let hF := hf.1
    let hP := groupSchemeActionProduct_isDeligneMumford T (OnBase F) hF
    let hT := groupSchemeActionTriple_isDeligneMumford T (OnBase F) hF
    let act := trivialDmStackGroupAction T F
    let p : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase F)).X (OnBase F).X := groupSchemeActionProjectionPseudofunctor T.X (OnBase F)
    let O := ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)
    ∀ {X : StackOver Pt[k]} {G : Grp (Over Pt[k])}
      (hX : IsDeligneMumford X.X) (_sep : dmFiniteTypeProperStacks.IsSeparatedStack X)
      (hTX : IsDeligneMumford (groupSchemeActionProduct G.X X).X)
      {B : StackInGroupoids.{u}} (hB : IsDeligneMumford B)
      {t' : StackInGroupoids.Hom (groupSchemeActionProduct G.X X).X B}
      {a : StackInGroupoids.Hom (groupSchemeActionProduct G.X X).X X.X}
      {L : DerivedCategory (DifferentialStackModules X.X)},
    let pX : StackInGroupoids.Hom (groupSchemeActionProduct G.X X).X X.X := groupSchemeActionProjectionPseudofunctor G.X X
    ∀
      {κ : L ⟶ dmDegreeZero (dmBaseDifferentials hX X.toBase)}
      {δ : (dmStackDerivedPullback pX hX hTX).obj L ≅
           (dmStackDerivedPullback a hX hTX).obj L}
      (_ : DifferentialsDescend hX hTX hB pX a X.toBase t' κ δ)
      {i : StackInGroupoids.Hom (OnBase F).X X.X}
      {coord : StackInGroupoids.Hom (schemeStack T.X.left) (schemeStack G.X.left)}
      {δ₁ : (dmStackDerivedPullback p hF hP).obj ((dmStackDerivedPullback i hX hF).obj L) ≅
        (dmStackDerivedPullback act.smul hF hP).obj ((dmStackDerivedPullback i hX hF).obj L)}
      (_ : IsRestrictedActionGroupoidIso i coord (actFst (G := G.X) X.toBase)
        (actFst (G := T.X) (OnBase F).toBase) pX a
        p act.smul hX hF hTX hP L δ δ₁)
      (hK : K = (dmStackDerivedPullback i hX hF).obj L)
      (_ : δ₁ = hK ▸ R.descent.descentIso),
    let N := (dmModulePullback i hX hF).obj (dmBaseDifferentials hX X.toBase)
    ∀ {M : DifferentialStackModules (OnBase F).X}
      (m : DmStackModuleLinearization Pt[k] T.X hF act hP hT M)
      (n : DmStackModuleLinearization Pt[k] T.X hF act hP hT N)
      (qn : SheafOfModules.isQuasicoherent O N)
      (d : M ⟶ N) (u : M ≅ moduleMovingSubsheaf 1 F hF N qn n),
      u.hom ≫ moduleMovingSubsheafInclusion 1 F hF N qn n = d →
      IsEquivariantModuleHom 1 F hF m n d →
      ∀ (φ : K ⟶ dmDegreeZero N),
        IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules (OnBase F).X) 0).map φ) →
        φ = eqToHom hK ≫ (dmStackDerivedPullback i hX hF).map κ ≫ dmDegreeZeroPullback i hX hF _ →
        ∀ (j : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase F)).X
            (groupSchemeActionProduct G.X X).X)
          (_ : j.vcomp (actFst (G := G.X) X.toBase) =
            (actFst (G := T.X) (OnBase F).toBase).vcomp coord)
          (b : Cell((groupSchemeActionProduct T.X (OnBase F)).X, X.X;
            p.vcomp i, j.vcomp pX))
          (c : Cell((groupSchemeActionProduct T.X (OnBase F)).X, X.X; act.smul.vcomp i, j.vcomp a)),
          CorrespondsOnDifferentials hF hX hP hTX hB i j pX
            a p act.smul b c X.toBase t' n.lin.hom →
        ∃ q : R.bundles.complex.X 0 ⟶ M, Epi q ∧ IsEquivariantModuleHom 1 F hF (R.bundles.lin 0) m q ∧
          DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map (q ≫ d)) =
            R.degreeZeroToComplex ≫ φ := by
  intro T hF hP hT act p O X G hX sep hTX B hB t' a L pX κ δ H i coord δ₁ res hK hδ N
    M m n qn d u hu hd φ hi hφ j e b c hc
  have hs := trivialDmStackGroupAction_smul_eq_proj T F
  refine movingSurjectionOfSquare (F := F) (hf := hf) (K := K) (M := M) (N := N) R m n qn d u hu hd φ hi ?_
  have hr := H.restrict hc
  have hl := twoTermUnitLaw_pullback_eq_id Pt[k] T.X hF act hP n.lin n.unit hs
  have he := R.descent.mapIso_unit hF act
  set_option backward.isDefEq.respectTransparency true in
  with_reducible_and_instances
    exact MovingBundleResolution.restrictedToDifferentials_square res (w := act.unitMap)
      (exists_actionProductCell G.X X) hs act.unitMap_snd act.one_smul
      (torus_cell_eq_of_unit (r := 1) act (Z := X) hX sep)
      hK R.descent.descentIso hδ he
      j e b c _ n.lin.hom
      hl
      hr φ hφ

end HodgeAtoms
