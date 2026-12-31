module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.extension_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.cotangent_map_ring_square
public import StacksFrontier.Cotangent.SheavesOfRings.FundamentalTriangle

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.tower_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.full_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.universal_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.extension_geometry
public section

open Stacks.Deformation (AlgebraExtension)

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X)))
local notation "I(" X ")" => schemeEtaleObj X (𝟙 X)
set_option quotPrecheck false in
local notation "Morph" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (schemeStack_isDeligneMumford _)
    (schemeStack_isDeligneMumford _)
set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor

open scoped Bicategory Pseudofunctor.StrongTrans

local notation "D(" X ")" => schemeStack_isDeligneMumford X
local notation "Rep(" X ")" => StackInGroupoids.toSchPseudofunctor (schemeStack X)


set_option backward.isDefEq.respectTransparency false in
theorem affineObstruction_scheme_conormal
    (R : CommRingCat.{u}) (U : Scheme.{u}) (eU : U ≅ Spec R) [IsAffine U]
    (J : ModuleCat.{u} R)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    (Y : Scheme.{u}) (a : U ⟶ Y)
    (A : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack Y)
      (schemeStackMap a)) :
  let M := (SheafOfModules.restrictScalars (structureSheafComparison (schemeStack U)).hom).obj
    ((etaleAssociatedModuleFunctor R U eU).obj J)
  ∀ ξ : A.cotangentObject (D(U)) (D(Y)).isAlgebraicStack ⟶
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧,
    ∃ (V : Scheme.{u}) (_ : IsAffine V) (j : U ⟶ V) (hj : IsSquareZeroThickening j)
      (b : V ⟶ Y) (γ : (show Rep(U) ⟶ Rep(Y) from schemeStackMap a) ≅ schemeStackMap j ≫ schemeStackMap b)
      (eJ : cotangentKernelInQuotientRing.{u + 1} (Morph j).structureMap ≅ M)
      (B : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack V)
        (schemeStackMap j)),
      (dmDerivedPullbackIdentityIso (schemeStack U) (D(U))).inv.app
        (A.cotangentObject (D(U)) (D(Y)).isAlgebraicStack) ≫
        (RelativeDmCotangentDescent (D(U)) (D(U)) (D(Y)).isAlgebraicStack
          (D(V)).isAlgebraicStack (schemeStackMap a) (schemeStackMap j) (𝟙 (Rep(U)))
          (schemeStackMap b) (Bicategory.leftUnitor (B := SchPseudofunctor.{u})
            (schemeStackMap a) ≪≫ γ) A B).val ≫
        (schemeCotangentPresentationIso j B).inv ≫
        (DerivedCategory.TStructure.t.truncGEπ (-1)).app
          (dmEtaleCotangentComplex (schemeStackMap j) (D(U)) (D(V))) ≫
        (cotangentSquareZeroQuotientTruncation (Morph j).structureMap
          (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2).hom ≫
        ((DerivedCategory.singleFunctor _ 0).map eJ.hom)⟦(1 : ℤ)⟧' = ξ := by
  intro M ξ
  let G := inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id (Rep(U))) (D(U)) (D(U))
  let φ : (ringedInverseImage G.geometric).obj
      ((ringedInverseImage (Morph a).geometric).obj (Struct Y)) ⟶ Struct U :=
    (ringedInverseImage G.geometric).map (Morph a).structureMap ≫ G.structureMap
  obtain ⟨c, hc⟩ := affineObstruction_tower_comparison.{u} U Y a A
  let hs : HasSheafify (etaleTopology (Rep(U))) CommRingCat.{u+1} :=
    CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
      (etaleTopology (Rep(U))) CommRingCat.{u+1}
  let hw : HasWeakSheafify (etaleTopology (Rep(U))) CommRingCat.{u+1} :=
    hs.isRightAdjoint
  let hwr : (etaleTopology (Rep(U))).WEqualsLocallyBijective CommRingCat.{u+1} :=
    Stacks.CategoryTheory.Sheaf.wEqualsLocallyBijectiveCommRingCat.{u+1,u+1,u+1} _
  obtain ⟨E, x, hx, he⟩ := affineObstruction_full_restriction.{u+1} φ M (c.inv ≫ ξ)
  obtain ⟨V, hV, j, hj, b, γ, i, hi, hg⟩ :=
    affineObstruction_extension_geometry.{u} R U eU J Y a E
  let h := (D(V)).isAlgebraicStack
  let B : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack V)
      (schemeStackMap j) := RelativeDmCotangentPresentation.ofSmoothAtlas (D(U)) h
        h.nonempty_smoothAtlas.some
  obtain ⟨v, hv⟩ := hc E V j b γ B i hi hg
  have hy : ∀ N, Function.Bijective (fun f : M ⟶ N => (v.hom ≫ x) ≫
      ((DerivedCategory.singleFunctor _ 0).map f)⟦(1 : ℤ)⟧') := by
    intro N
    simp only [Category.assoc]
    constructor
    · intro f g hfg
      exact (hx N).1 ((cancel_epi v.hom).mp hfg)
    · intro z
      obtain ⟨f, hf⟩ := (hx N).2 (v.inv ≫ z)
      exact ⟨f, (congrArg (v.hom ≫ ·) hf).trans (v.hom_inv_id_assoc z)⟩
  obtain ⟨uJ, hu⟩ := affineObstruction_universal_projection (X :=
    dmEtaleCotangentComplex (schemeStackMap j) (D(U)) (D(V)))
    (cotangentSquareZeroQuotientTruncation (Morph j).structureMap
      (squareZeroEtaleQuotient j hj).1 (squareZeroEtaleQuotient j hj).2) (v.hom ≫ x) hy
  refine ⟨V, hV, j, hj, b, γ, uJ, B, ?_⟩
  erw [hu]
  have hh := congrArg (fun z => z ≫ x) hv
  simp only [Category.assoc] at hh he
  erw [hh, he, c.hom_inv_id_assoc]


end HodgeAtoms.Stack
