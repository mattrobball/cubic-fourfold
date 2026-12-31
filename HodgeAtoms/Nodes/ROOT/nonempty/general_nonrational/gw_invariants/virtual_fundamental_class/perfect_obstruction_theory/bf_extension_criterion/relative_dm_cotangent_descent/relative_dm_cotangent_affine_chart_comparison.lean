module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_affine_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_scheme_site_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_inverse_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_etale_cotangent_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import StacksFrontier.AlgebraicGeometry.Etale.Morphisms.StandardResolution
public import StacksFrontier.Cotangent.Spaces.ModelCotangentAffineSections
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleSmallModelRingedTopos

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Oₑ[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "DMₛ[" W "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W)
local notation "Hₑ[" i "]" =>
  HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i
local notation "schMap" => HodgeAtoms.Stack.ofPresheafHom
set_option quotPrecheck false in
local notation "chartPull[" Y "," W "," eA "," p "]" =>
  Sheaf.modulePullback Oₑ[ofAlgSpace Y] Oₑ[schemeStack W]
    (inducedEtaleRingedToposMorphism (X := ofAlgSpace Y) (X' := schemeStack W)
      (schMap (yoneda.map p) ≫ schMap (Iso.inv eA).hom)
      (algebraicSpace_isDeligneMumford Y) DMₛ[W])
set_option quotPrecheck false in
local notation "modelH[" V "," t "," B "," hV "," hW "," i "]" =>
  (Stacks.AlgebraicGeometry.Space.smallEtaleModelModulesEquiv B V hV
    (Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t))).inverse.obj
    ((Stacks.AlgebraicGeometry.Space.modelRingedToposHom
      ((Stacks.AlgebraicGeometry.schemeSpaceMap (Over.homMk (ObjectProperty.homMk t)
        (by exact congrArg ObjectProperty.homMk (Category.comp_id t)))) :
        Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hW t) ⟶
          Stacks.AlgebraicGeometry.schemeSpace (Stacks.AlgebraicGeometry.siteObject B V hV hV (𝟙 V)))).cotangentComplex.homology i)

set_option backward.isDefEq.respectTransparency false in
/-- A ringed slice comparison, affine smooth cover, flat pullback for every complex,
scheme-site comparison for every degree, and the local criterion for quasi-coherence
of any module on the affine object. -/
@[blueprint "relative_dm_cotangent_affine_chart_comparison"]
structure RelativeDmCotangentAffineChartComparison
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (P : RelativeDmCotangentPresentation f) (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf Oₑ[X]))]
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) where
  e : (Over U) ≌ AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor
  canonical : e.functor = sliceForgetFunctor hX U
  continuous : Functor.IsContinuous e.functor ((etaleTopology X.toSchPseudofunctor).over U)
    (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
  continuousInv : Functor.IsContinuous e.inverse (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
    ((etaleTopology X.toSchPseudofunctor).over U)
  φ : (ringCatSheaf Oₑ[X]).over U ⟶
    (e.functor.sheafPushforwardContinuous RingCat.{u + 1}
      ((etaleTopology X.toSchPseudofunctor).over U)
      (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)).obj
      (ringCatSheaf Oₑ[ofAlgSpace U.V])
  iso : IsIso φ
  adjoint : (SheafOfModules.pushforward.{u + 1} φ).IsRightAdjoint
  /-- The ring identification is the identity on chart functions through the units. -/
  units : ∀ (D : Over U) (s : globalFunctions D.left.V.obj),
    let unit (Y : SchPseudofunctor.{u}) :=
      @CategoryTheory.toSheafify _ _ (etaleTopology Y) CommRingCat.{u + 1} _
        (Stacks.CategoryTheory.Sheaf.hasWeakSheafifyCommRingCat.{u + 1, u + 1, u + 1} _)
        (structurePresheaf Y)
    let j : (e.functor.obj D).V ⟶ D.left.V :=
      eqToHom (congrArg (fun F => (Functor.obj F D).V) canonical)
    (φ.hom.app (op D)).hom
      (((unit X.toSchPseudofunctor).app (op D.left)).hom s) =
      ((unit (ofAlgSpace U.V).toSchPseudofunctor).app (op (e.functor.obj D))).hom
        (globalFunctionsMap j.hom s)
  A : Scheme.{u}
  affine : IsAffine A
  eA : U.V ≅ AlgSpace.ofScheme.obj A
  cover : RelativeDmCotangentAffineCover P (A := A) (schMap eA.inv.hom ≫ U.v)
  /-- Smooth descent tested on the small étale pullbacks of an arbitrary module. -/
  descent : ∀ K : (SheafOfModules.{u + 1} (ringCatSheaf Oₑ[ofAlgSpace U.V])),
    (∀ (V : {V : P.base.U.Opens // IsAffineOpen V}) (j : cover.I V),
      SheafOfModules.isQuasicoherent (ringCatSheaf Oₑ[schemeStack (cover.W V j)])
        ((chartPull[U.V, cover.W V j, eA, cover.p V j]).obj K)) →
    SheafOfModules.isQuasicoherent (ringCatSheaf Oₑ[ofAlgSpace U.V]) K
  B : ∀ V, cover.I V → Stacks.AlgebraicGeometry.BigFppfSite.{u}
  hV : ∀ (V : {V : P.base.U.Opens // IsAffineOpen V}) (j : cover.I V), (B V j).Contains V.val.toScheme
  hW : ∀ (V : {V : P.base.U.Opens // IsAffineOpen V}) (j : cover.I V), (B V j).Contains (cover.W V j)
  comparison : ∀ (V : {V : P.base.U.Opens // IsAffineOpen V}) (j : cover.I V),
    RelativeDmCotangentSchemeSiteComparison (cover.t V j) (B V j) (hV V j) (hW V j)
  /-- Flat pullback along the actual chart composed with the first projection. -/
  flat : ∀ (V : {V : P.base.U.Opens // IsAffineOpen V}) (j : cover.I V) (i : ℤ)
      [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf Oₑ[schemeStack (cover.W V j)]))]
      (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf Oₑ[X]))),
    let v := schMap (yoneda.map V.val.ι) ≫ P.base.map
    let a := schMap (yoneda.map (cover.p V j)) ≫ (schMap eA.inv.hom ≫ U.v)
    let b := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f v a
      (schMap (yoneda.map (cover.t V j))) (cover.square V j)
    let k := b ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v
    Nonempty ((chartPull[U.V, cover.W V j, eA, cover.p V j]).obj
      ((SheafOfModules.pullback.{u + 1} φ).obj (((Hₑ[i]).obj L).over U)) ≅
      (Hₑ[i]).obj ((dmStackDerivedPullback (X' := schemeStack (cover.W V j))
        k hX DMₛ[cover.W V j]).obj L))
  /-- Comparison for the scheme map itself, simultaneously in all degrees. -/
  scheme : ∀ (V : {V : P.base.U.Opens // IsAffineOpen V}) (j : cover.I V) (i : ℤ)
      [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf Oₑ[schemeStack (cover.W V j)]))],
    Nonempty ((Hₑ[i]).obj (dmEtaleCotangentComplex (schemeStackMap (cover.t V j))
      DMₛ[cover.W V j] DMₛ[V.val.toScheme]) ≅
      (comparison V j).G.obj (modelH[V.val.toScheme, cover.t V j, B V j, hV V j, hW V j, i]))

end HodgeAtoms.Stack
