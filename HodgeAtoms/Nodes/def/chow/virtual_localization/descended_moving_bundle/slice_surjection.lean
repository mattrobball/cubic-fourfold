module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.ambient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.moving_surjection

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.restricted_surjection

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

attribute [local implicit_reducible] StackOver.toOver
seal DerivedCategory.Q in
/-- An action comparison over a slice inclusion suffices to realize the map to the moving differentials by a surjection. -/
theorem movingSurjectionOfSliceRestriction {k : Type u} [Field k]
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
    ∀ {G : {G : Grp (Over Pt[k]) // IsSplitTorusOver G}} {Y : EquivariantDMStack Pt[k] G},
    let X := Y.toStackOver
    ∀
      (hX : IsDeligneMumford X.X) (_sep : dmFiniteTypeProperStacks.IsSeparatedStack X)
      (hTX : IsDeligneMumford (groupSchemeActionProduct G.val.X X).X)
      {B : StackInGroupoids.{u}} (hB : IsDeligneMumford B)
      {t' : StackInGroupoids.Hom (groupSchemeActionProduct G.val.X X).X B}
      {a : StackInGroupoids.Hom (groupSchemeActionProduct G.val.X X).X X.X}
      {L : DerivedCategory (DifferentialStackModules X.X)},
    let pX : StackInGroupoids.Hom (groupSchemeActionProduct G.val.X X).X X.X := groupSchemeActionProjectionPseudofunctor G.val.X X
    ∀
      {κ : L ⟶ dmDegreeZero (dmBaseDifferentials hX X.toBase)}
      {δ : (dmStackDerivedPullback pX hX hTX).obj L ≅
           (dmStackDerivedPullback a hX hTX).obj L}
      (_ : DifferentialsDescend hX hTX hB pX a X.toBase t' κ δ)
      {i : StackOver.Hom (OnBase F) (OnBase Y.stack)}
      {coord : StackInGroupoids.Hom (schemeStack T.X.left) (schemeStack G.val.X.left)}
      {δ₁ : (dmStackDerivedPullback p hF hP).obj ((dmStackDerivedPullback i.left hX hF).obj L) ≅
        (dmStackDerivedPullback act.smul hF hP).obj ((dmStackDerivedPullback i.left hX hF).obj L)}
      (_ : IsRestrictedActionGroupoidIso i.left coord (actFst (G := G.val.X) X.toBase)
        (actFst (G := T.X) (OnBase F).toBase) pX a
        p act.smul hX hF hTX hP L δ δ₁)
      (hK : K = (dmStackDerivedPullback i.left hX hF).obj L)
      (_ : δ₁ = hK ▸ R.descent.descentIso),
    let N := (dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX X.toBase)
      ∀ (φ : K ⟶ dmDegreeZero N),
        IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules (OnBase F).X) 0).map φ) →
        φ = eqToHom hK ≫ (dmStackDerivedPullback i.left hX hF).map κ ≫ dmDegreeZeroPullback i.left hX hF _ →
    ∀ {M : DifferentialStackModules (OnBase F).X}
      (m : DmStackModuleLinearization Pt[k] T.X hF act hP hT M)
      (n : DmStackModuleLinearization Pt[k] T.X hF act hP hT N)
      (qn : SheafOfModules.isQuasicoherent O N)
      (d : M ⟶ N) (u : M ≅ moduleMovingSubsheaf 1 F hF N qn n),
      u.hom ≫ moduleMovingSubsheafInclusion 1 F hF N qn n = d →
      IsEquivariantModuleHom 1 F hF m n d →
        (∃ (j : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase F)).X
            (groupSchemeActionProduct G.val.X X).X)
          (_ : j.vcomp (actFst (G := G.val.X) X.toBase) =
            (actFst (G := T.X) (OnBase F).toBase).vcomp coord)
          (b : Cell((groupSchemeActionProduct T.X (OnBase F)).X, X.X;
            (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)).vcomp i.left, j.vcomp pX))
          (c : Cell((groupSchemeActionProduct T.X (OnBase F)).X, X.X; act.smul.vcomp i.left, j.vcomp a)),
          CorrespondsOnDifferentials hF hX hP hTX hB i.left j pX
            a p act.smul b c X.toBase t' n.lin.hom) →
        ∃ q : R.bundles.complex.X 0 ⟶ M, Epi q ∧ IsEquivariantModuleHom 1 F hF (R.bundles.lin 0) m q ∧
          DerivedCategory.Q.map ((CochainComplex.singleFunctor _ 0).map (q ≫ d)) =
            R.degreeZeroToComplex ≫ φ := by
  intro T hF hP hT act p O G Y X hX sep hTX B hB t' a L pX κ δ H i coord δ₁ res hK hδ N
    φ hi hφ M m n qn d u hu hd h
  refine h.elim fun j h => h.elim fun e h => h.elim fun b h => h.elim fun c hc => ?_
  exact @movingSurjectionOfRestriction.{u} k _ F hf K R X G.val hX sep hTX B hB t' a L κ δ H
    i.left coord δ₁ res hK hδ M m n qn d u hu hd φ hi hφ j e b c hc

end HodgeAtoms
