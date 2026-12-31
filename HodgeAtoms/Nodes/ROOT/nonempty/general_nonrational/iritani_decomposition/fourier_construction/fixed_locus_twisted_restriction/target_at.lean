module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_point_of
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_translation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.translated_point
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.to_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas

public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)

open scoped MonObj
open CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "Base(" S ")" => (⟨schemeStack S, 𝟙 (St (schemeStack S))⟩ : StackOver S)
local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor instCategoryDerivedCategory
attribute [local irreducible] RelativeDmCotangentPresentation.cotangentObject
set_option cleanup.letToHave false

/-- A translation of a scheme at a group point supplies both the cotangent
comparison at that section and its tangent action with the specified coefficient. -/
theorem bigJFixed_target_at {S Y : Scheme.{0}} {G : Over S} [GrpObj G] [Flat G.hom]
    {y : StackInGroupoids.Hom (schemeStack Y) (schemeStack S)}
    (a : DmStackGroupAction (G := G) (schemeStack Y) y)
    (t : Over.mk (𝟙 S) ⟶ G)
    (hY : IsDeligneMumford (schemeStack Y)) (hS : IsAlgebraicStack (schemeStack S))
    (hU : IsDeligneMumford (groupSchemeActionProduct G ⟨schemeStack Y,y⟩).X)
    (hV : IsAlgebraicStack (groupSchemeActionProduct G Base(S)).X)
    (A : RelativeDmCotangentPresentation y)
    {K : D[schemeStack Y]} (hK : IsBundleComplex K) (φ : K ≅ A.cotangentObject hY hS)
    (u : St (schemeStack Y) ⟶ St (schemeStack Y)) (eu : u ≫ y ≅ y ≫ 𝟙 (St (schemeStack S))) :
    let M : StackOver S := ⟨schemeStack Y,y⟩
    let p : St (groupSchemeActionProduct G M).X ⟶ St (schemeStack Y) := pr[G,M]
    ∀ (w : St (schemeStack Y) ⟶ St (groupSchemeActionProduct G M).X)
      (hp : w ≫ p ≅ 𝟙 _) (ha : w ≫ a.smul ≅ u),
      w.vcomp (actFst (G := G) y) = y.vcomp (schemeStackMap t.left) →
    let P := dmStackDerivedPullback p hY hU
    let R := dmStackDerivedPullback a.smul hY hU
    ∃ (s : DmStackGroupAction (G := G) Base(S).X Base(S).toBase)
      (_hs : s.smul = pr[G,Base(S)])
      (m : EquivariantDmStackMorphism (schemeStack Y) Base(S).X y Base(S).toBase y a s)
      (B : RelativeDmCotangentPresentation m.onProduct),
    let θ := dmCotangentTorusLinearization (X := M) (Y := Base(S)) m hY hS hU hV A B inferInstance
    let lin := P.mapIso φ ≪≫ θ ≪≫ R.mapIso φ.symm
    let id₀ := Pseudofunctor.StrongTrans.id (St (schemeStack Y))
    let I := dmStackDerivedPullback id₀ hY hY
    let U := dmStackDerivedPullback u hY hY
    let d := (RelativeDmCotangentDescent hY hY hS hS y y u (𝟙 _) eu A A).val
    let L := A.cotangentObject hY hS
    (dmEtaleDerivedTriangleComparison a.smul w u ha hU hY hY).hom.app L ≫ d =
      (dmStackDerivedPullback w hU hY).map θ.inv ≫
        (dmEtaleDerivedTriangleComparison p w id₀ hp hU hY hY).hom.app L ≫
        (dmDerivedPullbackIdentityIso (schemeStack Y) hY).hom.app L ∧
    ∃ β : R.obj (complexDual K) ⟶ P.obj (complexDual K),
      β ≫ dualPullback hY hU p K = dualPullback hY hU a.smul K ≫ complexDualMap lin.hom ∧
      ∃ _ : IsIso d,
        letI := bigJFixed_dualPullback_isIso hY hY id₀ hK
        let v := I.map φ.hom ≫ (dmDerivedPullbackIdentityIso (schemeStack Y) hY).hom.app
          (A.cotangentObject hY hS) ≫ inv d ≫ U.map φ.inv
        let b := dualPullback hY hY u K ≫ complexDualMap v ≫ inv (dualPullback hY hY id₀ K)
        bigJFixed_target_point hY hU p a.smul (actFst (G := G) y)
          (y.vcomp (schemeStackMap t.left)) (complexDual K) β u b := by
  intro M p w hp ha hw P R
  obtain ⟨s,hs,⟨m⟩⟩ := equivariantDmToBase M a
  let B : RelativeDmCotangentPresentation m.onProduct :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hU hV hV.nonempty_smoothAtlas.some
  refine ⟨s,hs,m,B,?_⟩
  intro θ lin id₀ I U d L
  exact ⟨bigJFixed_target_translation M m t w hp hw hY hS hU hV inferInstance hs A B u ha eu,
    bigJFixed_translated_point m hs t hY hS hU hV A B hK φ u eu w hp ha hw⟩

end HodgeAtoms.Stack
