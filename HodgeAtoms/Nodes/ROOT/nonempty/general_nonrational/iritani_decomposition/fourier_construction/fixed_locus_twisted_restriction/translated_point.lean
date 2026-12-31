module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_point_of
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_translation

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

/-- The tangent linearization at a group point is represented in the
prescribed bundle by the inverse differential of the translation. -/
theorem bigJFixed_translated_point {S Y : Scheme.{0}} {G : Over S} [GrpObj G] [Flat G.hom]
    {y : StackInGroupoids.Hom (schemeStack Y) (schemeStack S)}
    {a : DmStackGroupAction (G := G) (schemeStack Y) y}
    {s : DmStackGroupAction (G := G) Base(S).X Base(S).toBase}
    (m : EquivariantDmStackMorphism (schemeStack Y) Base(S).X y Base(S).toBase y a s)
    (hs : s.smul = pr[G,Base(S)]) (t : Over.mk (𝟙 S) ⟶ G)
    (hY : IsDeligneMumford (schemeStack Y)) (hS : IsAlgebraicStack (schemeStack S))
    (hU : IsDeligneMumford (groupSchemeActionProduct G ⟨schemeStack Y,y⟩).X)
    (hV : IsAlgebraicStack (groupSchemeActionProduct G Base(S)).X)
    (A : RelativeDmCotangentPresentation y) (B : RelativeDmCotangentPresentation m.onProduct)
    {K : D[schemeStack Y]} (hK : IsBundleComplex K) (φ : K ≅ A.cotangentObject hY hS)
    (u : St (schemeStack Y) ⟶ St (schemeStack Y)) (eu : u ≫ y ≅ y ≫ 𝟙 (St (schemeStack S))) :
    let M : StackOver S := ⟨schemeStack Y,y⟩
    let p : St (groupSchemeActionProduct G M).X ⟶ St (schemeStack Y) := pr[G,M]
    ∀ (w : St (schemeStack Y) ⟶ St (groupSchemeActionProduct G M).X)
      (_hp : w ≫ p ≅ 𝟙 _) (_ha : w ≫ a.smul ≅ u),
      w.vcomp (actFst (G := G) y) = y.vcomp (schemeStackMap t.left) →
    let P := dmStackDerivedPullback p hY hU
    let R := dmStackDerivedPullback a.smul hY hU
    let θ := dmCotangentTorusLinearization (X := M) (Y := Base(S)) m hY hS hU hV A B inferInstance
    let lin := P.mapIso φ ≪≫ θ ≪≫ R.mapIso φ.symm
    let id₀ := Pseudofunctor.StrongTrans.id (St (schemeStack Y))
    let I := dmStackDerivedPullback id₀ hY hY
    let U := dmStackDerivedPullback u hY hY
    let d := (RelativeDmCotangentDescent hY hY hS hS y y u (𝟙 _) eu A A).val
    ∃ β : R.obj (complexDual K) ⟶ P.obj (complexDual K),
      β ≫ dualPullback hY hU p K = dualPullback hY hU a.smul K ≫ complexDualMap lin.hom ∧
      ∃ _ : IsIso d,
        letI := bigJFixed_dualPullback_isIso hY hY id₀ hK
        let v := I.map φ.hom ≫ (dmDerivedPullbackIdentityIso (schemeStack Y) hY).hom.app
          (A.cotangentObject hY hS) ≫ inv d ≫ U.map φ.inv
        let b := dualPullback hY hY u K ≫ complexDualMap v ≫ inv (dualPullback hY hY id₀ K)
        bigJFixed_target_point hY hU p a.smul (actFst (G := G) y)
          (y.vcomp (schemeStackMap t.left)) (complexDual K) β u b := by
  intro M p w hp ha hw P R θ lin id₀ I U d
  have hd := bigJFixed_target_translation M m t w hp hw hY hS hU hV inferInstance hs A B u ha eu
  have := bigJFixed_dualPullback_isIso hU hY p hK
  let β := (dualPullback hY hU a.smul K ≫ complexDualMap lin.hom) ≫ inv (dualPullback hY hU p K)
  have hb : β ≫ dualPullback hY hU p K = dualPullback hY hU a.smul K ≫ complexDualMap lin.hom := by
    unfold β
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact ⟨β,hb,bigJFixed_target_point_of hY hU p a.smul (actFst (G := G) y)
    (y.vcomp (schemeStackMap t.left)) w hw u hp ha hK φ θ d hd β hb⟩

end HodgeAtoms.Stack
