module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_sections_spectral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_transport
import Mathlib.CategoryTheory.Adjunction.Additive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.index_spectral
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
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



/-- A spectral retract under two additive functors and a change of the middle object. Let a
retract of `K` be spectral for an operator minus the identity. Its image under an additive functor,
carried to an isomorphic object, then its image under a second additive functor, carried back, is
spectral for the image of the operator under the composite minus the identity. -/
theorem bigJFixed_spectral_sections {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
    [Preadditive C₁] [Preadditive C₂] [Preadditive C₃] (G : C₁ ⥤ C₂) [G.Additive]
    (Φ : C₂ ⥤ C₃) [Φ.Additive] {X K : C₁} {A : C₂} (τ : A ≅ G.obj K) (b : K ⟶ K)
    (R₀ : Retract X K) (h : bigJFixed_spectral_retract (b - 𝟙 K) R₀) :
    bigJFixed_spectral_retract ((G ⋙ Φ).map b - 𝟙 ((G ⋙ Φ).obj K))
      ((((R₀.map G).trans τ.symm.retract).map Φ).trans (Φ.mapIso τ.symm).symm.retract) := by
  have h1 := bigJFixed_spectral_transport _ (Φ.mapIso τ.symm) _
    (bigJFixed_spectral_map Φ _ _
      (bigJFixed_spectral_transport _ τ _ (bigJFixed_spectral_map G _ _ h)))
  have eq : (Φ.mapIso τ.symm).hom ≫ Φ.map (τ.hom ≫ G.map (b - 𝟙 K) ≫ τ.inv) ≫
      (Φ.mapIso τ.symm).inv = (G ⋙ Φ).map b - 𝟙 ((G ⋙ Φ).obj K) := by
    simp only [Functor.mapIso_hom, Functor.mapIso_inv, Iso.symm_hom, Iso.symm_inv,
      ← Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc,
      Functor.map_sub, Functor.comp_map, Functor.comp_obj]
    rw [G.map_id, Φ.map_id]
  rw [eq] at h1
  exact h1

/-- The fixed summand of the sections of the centre on a test stack. Let a retract of the pullback
of a complex along `p` be spectral for an operator minus the identity. Pull it back to a curve,
push it forward to the base of the curve and pull it back to a test stack: the retract so obtained
of the sections of the pullback along the composite is spectral for the induced operator minus the
identity. -/
theorem bigJFixed_class_centre_spectral {M U W Y B : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y) (hW : IsDeligneMumford W)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M) (hB : IsDeligneMumford B)
    (p : StackInGroupoids.Hom W Y) (π : StackInGroupoids.Hom U M)
    (F : StackInGroupoids.Hom U W) (x : StackInGroupoids.Hom B M) (K : D[Y]) {N : D[W]}
    (R₀ : Retract N ((dmStackDerivedPullback p hY hW).obj K))
    (b : (dmStackDerivedPullback p hY hW).obj K ⟶ (dmStackDerivedPullback p hY hW).obj K)
    (h : bigJFixed_spectral_retract (b - 𝟙 _) R₀) :
    let L : D[W] ⥤ D[B] := dmStackDerivedPullback F hW hU ⋙ (R*(π,hM,hU) : D[U] ⥤ D[M]) ⋙
      dmStackDerivedPullback x hM hB
    let e : L.obj ((dmStackDerivedPullback p hY hW).obj K) ≅ (dmStackDerivedPullback x hM hB).obj
        ((R*(π,hM,hU)).obj ((dmStackDerivedPullback (F.vcomp p) hY hU).obj K)) :=
      (dmStackDerivedPullback x hM hB).mapIso ((R*(π,hM,hU) : D[U] ⥤ D[M]).mapIso
        ((dmDerivedPullbackCompIso p F hY hW hU).symm.app K))
    bigJFixed_spectral_retract (L.map b - 𝟙 (L.obj ((dmStackDerivedPullback p hY hW).obj K)))
      (((((R₀.map (dmStackDerivedPullback F hW hU)).trans
        ((dmDerivedPullbackCompIso p F hY hW hU).app K).symm.retract).map (R*(π,hM,hU))).map
          (dmStackDerivedPullback x hM hB)).trans e.symm.retract) := by
  intro L e
  have adj : dmStackDerivedPullback π hM hU ⊣ R*(π,hM,hU) :=
    (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism π hM hU)).derivedAdj
  have hL : (dmStackDerivedPullback π hM hU).Additive := dmStackDerivedPullback_additive π hM hU
  have hR : (R*(π,hM,hU)).Additive := adj.right_adjoint_additive
  have hF : (dmStackDerivedPullback F hW hU).Additive := dmStackDerivedPullback_additive F hW hU
  have hH : (dmStackDerivedPullback x hM hB).Additive := dmStackDerivedPullback_additive x hM hB
  exact bigJFixed_spectral_sections (dmStackDerivedPullback F hW hU)
    ((R*(π,hM,hU) : D[U] ⥤ D[M]) ⋙ dmStackDerivedPullback x hM hB)
    ((dmDerivedPullbackCompIso p F hY hW hU).app K) b R₀ h

end HodgeAtoms.Stack
