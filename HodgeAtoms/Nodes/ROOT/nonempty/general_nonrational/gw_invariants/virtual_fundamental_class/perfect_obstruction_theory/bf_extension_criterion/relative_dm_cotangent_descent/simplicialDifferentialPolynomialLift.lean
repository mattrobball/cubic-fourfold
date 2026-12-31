module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction.api
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_source.presheafCotangentWhiskerIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeInclusionCocontinuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareGenerators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import StacksFrontier.CategoryTheory.Sites.Modules.RestrictionSheafTensor
import StacksFrontier.AlgebraicGeometry.Stacks.RestrictionToAlgebraicSpaceTensor
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedPoint
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.PullbackModel

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Level" X:arg => StackInGroupoids.toSchPseudofunctor (ofAlgSpace X)
local notation "Chart" X:arg => AlgebraicSpaceEtaleObject (Level X)
local notation "Ring" X:arg => structureSheafCommRing (Level X)
local notation "Incl" D:arg n:arg => SimplicialSpaceEtaleSite.degreeInclusion D n
local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)
local notation "EtMap" X:arg Y:arg f:arg =>
  inducedEtaleRingedToposMorphism (SpaceMap f)
    (algebraicSpace_isDeligneMumford Y) (algebraicSpace_isDeligneMumford X)

/-- Transport across a split ring square lifts polynomial elements compatibly with a face. -/
@[blueprint "simplicial_differential_polynomial_lift"]
private theorem simplicialDifferentialPolynomialLift
    {R S T V : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing V]
    {B : CommAlgCat.{u} R} {C : CommAlgCat.{u} S} {D : CommAlgCat.{u} T} {E : CommAlgCat.{u} V}
    (a : R →+* S) (b : B →+* C) (a' : S →+* R) (b' : C →+* B)
    (ha : a.comp a' = RingHom.id S) (hb : b.comp b' = RingHom.id C)
    (i : R →+* T) (j : B →+* D) (c : T →+* V) (d : D →+* E)
    (p : S →+* V) (q : C →+* E)
    (hp : ∀ x, p (a x) = c (i x)) (hq : ∀ y, q (b y) = d (j y))
    (m : ℕ) (x : TauCeti.PolynomialResolution.stage S C m) :
    ∃ y : TauCeti.PolynomialResolution.stage R B m,
      TauCeti.PolynomialResolution.map a b m y = x ∧
      TauCeti.PolynomialResolution.map c d m (TauCeti.PolynomialResolution.map i j m y) =
        TauCeti.PolynomialResolution.map p q m x := by
  let y := TauCeti.PolynomialResolution.map a' b' m x
  have h : TauCeti.PolynomialResolution.map a b m y = x := by
    have e := TauCeti.PolynomialResolution.map_comp a' b' a b m
    rw [ha, hb, TauCeti.PolynomialResolution.map_id] at e
    exact congrFun (congrArg DFunLike.coe e.symm) x
  refine ⟨y, h, ?_⟩
  have e := TauCeti.PolynomialResolution.map_comp a b p q m
  rw [show p.comp a = c.comp i from RingHom.ext hp,
      show q.comp b = d.comp j from RingHom.ext hq,
      TauCeti.PolynomialResolution.map_comp] at e
  exact (congrFun (congrArg DFunLike.coe e) y).trans
    (congrArg (TauCeti.PolynomialResolution.map p q m) h)

set_option backward.isDefEq.respectTransparency false in
/-- Lift the two chart generators across the same total-site restriction. -/
@[blueprint "simplicial_differential_chart_lift"]
theorem simplicialDifferentialChartLift
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} {k n : SemiSimplexCategoryᵒᵖ}
    {A : Sheaf (SimplicialSpaceEtaleSite.topology D) CommRingCat.{u + 1}}
    (s : A ⟶ SimplicialSpaceEtaleSite.structureSheaf D)
    {An : Sheaf (etaleTopology (Level (D.obj n))) CommRingCat.{u + 1}}
    {Ak : Sheaf (etaleTopology (Level (D.obj k))) CommRingCat.{u + 1}}
    (sn : An ⟶ Ring (D.obj n)) (sk : Ak ⟶ Ring (D.obj k))
    (αn : (Incl D n).op ⋙ A.obj ≅ An.obj) (αk : (Incl D k).op ⋙ A.obj ≅ Ak.obj)
    (m : ℕ) (W : Chart (D.obj n)) (U : Chart (D.obj k))
    (f : (Incl D k).obj U ⟶ (Incl D n).obj W)
    (a₀ : An.obj.obj (op W) →+* Ak.obj.obj (op U))
    (b₀ : (Ring (D.obj n)).obj.obj (op W) →+* (Ring (D.obj k)).obj.obj (op U))
    (x : ((presheafCotangentAugmentedStages sn.hom).obj
      (op (SimplexCategory.mk m))).left.right.obj (op W)) :
    let j := op (SimplexCategory.mk m)
    let V := op ((Incl D n).obj W)
    let V' := op ((Incl D k).obj U)
    let B := SimplicialSpaceEtaleSite.structureSheaf D
    let βn := simplicialDegreeStructureSheafIso (X := D) n
    let βk := simplicialDegreeStructureSheafIso (X := D) k
    (∀ z, a₀ (αn.hom.app (op W) z) = αk.hom.app (op U) (A.obj.map f.op z)) →
    (∀ z, b₀ (βn.inv.app (op W) z) = βk.inv.app (op U) (B.obj.map f.op z)) →
    let BV := @CommAlgCat.of (A.obj.obj V) _ (B.obj.obj V) _ (s.hom.app V).hom.toAlgebra
    let BV' := @CommAlgCat.of (A.obj.obj V') _ (B.obj.obj V') _ (s.hom.app V').hom.toAlgebra
    let BW := @CommAlgCat.of (An.obj.obj (op W)) _ ((Ring (D.obj n)).obj.obj (op W)) _
      (sn.hom.app (op W)).hom.toAlgebra
    let BU := @CommAlgCat.of (Ak.obj.obj (op U)) _ ((Ring (D.obj k)).obj.obj (op U)) _
      (sk.hom.app (op U)).hom.toAlgebra
    let eW := PresheafPolynomial.stageEquiv sn.hom (op W) (m + 1)
    let eU := PresheafPolynomial.stageEquiv sk.hom (op U) (m + 1)
    let eV := PresheafPolynomial.stageEquiv s.hom V (m + 1)
    let eV' := PresheafPolynomial.stageEquiv s.hom V' (m + 1)
    let x' := eU.symm (TauCeti.PolynomialResolution.map (B := BW) (C := BU) a₀ b₀ (m+1) (eW x))
    ∃ z : ((presheafCotangentAugmentedStages s.hom).obj j).left.right.obj V,
      let z' := ((presheafCotangentAugmentedStages s.hom).obj j).left.right.map f.op z
      eW.symm (TauCeti.PolynomialResolution.map (B := BV) (C := BW)
        (αn.hom.app (op W)).hom (βn.inv.app (op W)).hom (m+1) (eV z)) = x ∧
      eU.symm (TauCeti.PolynomialResolution.map (B := BV') (C := BU)
        (αk.hom.app (op U)).hom (βk.inv.app (op U)).hom (m+1) (eV' z')) = x' := by
  intro j V V' B βn βk h₁ h₂ BV BV' BW BU eW eU eV eV' x'
  obtain ⟨y, hy, hy'⟩ := simplicialDifferentialPolynomialLift
    (B := BV) (C := BW) (D := BV') (E := BU)
    (αn.hom.app (op W)).hom (βn.inv.app (op W)).hom
    (αn.inv.app (op W)).hom (βn.hom.app (op W)).hom
    (congrArg (fun t => (t.app (op W)).hom) αn.inv_hom_id)
    (congrArg (fun t => (t.app (op W)).hom) βn.hom_inv_id)
    (A.obj.map f.op).hom (B.obj.map f.op).hom
    (αk.hom.app (op U)).hom (βk.inv.app (op U)).hom a₀ b₀ h₁ h₂ (m + 1) (eW x)
  let z := eV.symm y
  let z' := ((presheafCotangentAugmentedStages s.hom).obj j).left.right.map f.op z
  refine ⟨z, ?_, ?_⟩
  · apply eW.injective
    rw [eW.apply_symm_apply, show eV z = y from eV.apply_symm_apply y]
    exact hy
  · apply eU.injective
    have hr : TauCeti.PolynomialResolution.map (B := BV) (C := BV')
        (A.obj.map f.op).hom (B.obj.map f.op).hom (m+1) (eV z) = eV' z' :=
      congrFun (congrArg DFunLike.coe (presheafPolynomialStageEquiv_restriction
        s.hom f.op (m+1))) z
    dsimp only [x']
    rw [eU.apply_symm_apply, eU.apply_symm_apply, ← hr,
      show eV z = y from eV.apply_symm_apply y]
    exact hy'


end HodgeAtoms.Stack
