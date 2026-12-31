module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_marks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_side_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] Abelian.hasFiniteBiproducts Limits.hasBinaryBiproducts_of_finite_biproducts

open CategoryTheory.Limits Opposite MarkedCurveSections
open scoped ZeroObject
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "base" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))



local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- The isomorphism of pullback functors given by an equality of maps is the transport along this
equality. -/
theorem bigJFixed_twoMorphism_eqToIso_app {X Y : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) {f g : St Y ⟶ St X} (h : f = g) (K : D[X]) :
    (dmEtaleDerivedTwoMorphism hX hY (eqToIso h)).hom.app K =
      eqToHom (congrArg (fun c : St Y ⟶ St X => (dmStackDerivedPullback c hX hY).obj K) h) := by
  subst h
  exact dmEtaleDerivedTwoMorphism_refl_app hX hY f K

/-- The two coordinates of a pulled back complex on a test stack. Let `u` be a map from a test
stack to `C`, and let a square `pF ≫ i = J ≫ pY` of maps from `C` to `Y` commute. The comparison of
the pullbacks of a complex on `Y` along the two composites, followed by the composition
isomorphisms along `i`, `pF` and `u`, is the composite of the composition isomorphisms along `pY`,
`J` and `u` and the pullback along `u` of the comparison on `C` given by the square. -/
theorem bigJFixed_power_coordinate {B C C' F Y : StackInGroupoids.{0}} (hB : IsDeligneMumford B)
    (hC : IsDeligneMumford C) (hC' : IsDeligneMumford C') (hF : IsDeligneMumford F)
    (hY : IsDeligneMumford Y) (u : St B ⟶ St C) (pF : St C ⟶ St F) (i : St F ⟶ St Y)
    (J : St C ⟶ St C') (pY : St C' ⟶ St Y) (hk : pF ≫ i = J ≫ pY) (K : D[Y]) :
    (dmEtaleDerivedTwoMorphism hY hB (Bicategory.associator u J pY ≪≫
        Bicategory.whiskerLeftIso u (eqToIso hk.symm) ≪≫
        (Bicategory.associator u pF i).symm)).hom.app K ≫
      (dmDerivedPullbackCompIso i (u ≫ pF) hY hF hB).hom.app K ≫
      (dmDerivedPullbackCompIso pF u hF hC hB).hom.app ((dmStackDerivedPullback i hY hF).obj K) =
    ((dmDerivedPullbackCompIso pY (u ≫ J) hY hC' hB).app K ≪≫
      (dmDerivedPullbackCompIso J u hC' hC hB).app ((dmStackDerivedPullback pY hY hC').obj K) ≪≫
      ((dmStackDerivedPullback u hC hB).mapIso (((dmDerivedPullbackCompIso i pF hY hF hC).app K).symm ≪≫
        eqToIso (congrArg (fun c : St C ⟶ St Y => (dmStackDerivedPullback c hY hC).obj K) hk) ≪≫
        (dmDerivedPullbackCompIso pY J hY hC' hC).app K)).symm).hom := by
  have a1 := dmDerivedPullbackCompIso_assoc_app hY hC' hC hB pY J u K
  have a2 := dmDerivedPullbackCompIso_assoc_app hY hF hC hB i pF u K
  have wl := dmDerivedPullbackCompIso_whiskerLeft_app hY hC hB u (eqToIso hk.symm) K
  have he := bigJFixed_twoMorphism_eqToIso_app hY hC hk.symm K
  have hinv : (dmEtaleDerivedTwoMorphism hY hB (Bicategory.associator u pF i).symm).hom.app K ≫
      (dmEtaleDerivedTwoMorphism hY hB (Bicategory.associator u pF i)).hom.app K = 𝟙 _ := by
    rw [← dmEtaleDerivedTwoMorphism_trans_app, Iso.symm_self_id, dmEtaleDerivedTwoMorphism_refl_app]
  rw [dmEtaleDerivedTwoMorphism_trans_app, dmEtaleDerivedTwoMorphism_trans_app]
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_inv, Iso.symm_hom, Iso.trans_inv,
    Iso.app_inv, Iso.symm_inv, eqToIso.inv, Category.assoc, Functor.map_comp]
  rw [← a2, reassoc_of% hinv, reassoc_of% wl, he, ← reassoc_of% a1]
  have hc : (dmStackDerivedPullback u hC hB).map ((dmDerivedPullbackCompIso pY J hY hC' hC).hom.app K) ≫
      (dmStackDerivedPullback u hC hB).map ((dmDerivedPullbackCompIso pY J hY hC' hC).inv.app K) =
      𝟙 _ :=
    (((dmStackDerivedPullback u hC hB).map_comp _ _).symm.trans
      (congrArg (dmStackDerivedPullback u hC hB).map
        ((dmDerivedPullbackCompIso pY J hY hC' hC).hom_inv_id_app K))).trans
      ((dmStackDerivedPullback u hC hB).map_id _)
  rw [reassoc_of% hc]

end HodgeAtoms.Stack
