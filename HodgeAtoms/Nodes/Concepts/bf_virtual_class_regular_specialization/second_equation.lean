module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_difference
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.second_functional
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.conormal_sections
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack_hom_t.api

public section

open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HomologicalComplex

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

open scoped AlgebraicGeometry TensorProduct

open HodgeAtoms.doubleExtRees

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A second-symbol functional representing the given class on one frame
transfers to a second frame through the common ambient chart. -/
theorem regularSpecialization_secondEquation
    {K : Type} [Field K] {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (M₁ M₀ : StackFiniteLocallyFreeModule X.X) (δ : M₀.carrier ⟶ M₁.carrier)
    (P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution))
    (b₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₀) ≅ P.zero.dual)
    (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₁) ≅ P.neg.dual)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ) ≫ b₁.hom =
        b₀.hom ≫ (MonoidalClosed.pre P.differential).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.X.toSchPseudofunctor))))
    (W V C : RelativeConeEmbeddingChart p.left)
    [IsAffine W.P] [IsAffine V.P] [IsAffine C.P]
    [IsAffine W.U] [IsAffine V.U] [IsAffine C.U]
    (a : NormalSheafChartChange p.left coneSchemeMapComp C W)
    (b : NormalSheafChartChange p.left coneSchemeMapComp C V)
    (n m : ℕ)
    (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
    (s : Fin n → M₁.carrier.val.obj (op W.point))
    (v : letI := V.isClosedImmersion; Fin m → Γ(V.i.conormal.obj, ⊤))
    (t : Fin m → M₁.carrier.val.obj (op V.point))
    (hw : IsConormalFrame hX.1 hB.1 E.presentation P.differential
      (P.iso.hom ≫ E.morphism) M₁ b₁ W w s)
    (hv : IsConormalFrame hX.1 hB.1 E.presentation P.differential
      (P.iso.hom ≫ E.morphism) M₁ b₁ V v t) :
    letI := W.isClosedImmersion
    letI := V.isClosedImmersion
    letI := C.isClosedImmersion
    let pt := fun (D : RelativeConeEmbeddingChart p.left)
      (q : NormalSheafChartChange p.left coneSchemeMapComp C D) =>
      (show C.point ⟶ D.point from
        (Pseudofunctor.CoGrothendieck.ι X.X.toSchPseudofunctor C.U).map
          ((q.sourceCell.hom.as.app ⟨op C.U⟩).toNatTrans.app ⟨⟨𝟙 C.U⟩⟩) ≫
          (Pseudofunctor.CoGrothendieck.map D.toSource).map
            (schemeStackHomT C.U (𝟙 C.U ≫ q.ambient.chartMap)))
    ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (r : x ⟶ C.point) [IsAffine x.base]
      {H : Scheme.{0}} (h : H ⟶ C.P) (y : x.base ⟶ H) (_hy : y ≫ h = r.base ≫ C.i)
      {F : Type} [CommRing F] (ν : Γ(x.base, ⊤) ≃+* F) (M : Ideal Γ(H, ⊤)),
      let L := RingHom.ker (Limits.pullback.fst h C.i).appTop.hom
      ∀ (χ : doubleExtRees M L →+* F), χ (u M L) = 0 → χ (doubleExtRees.v M L) = 0 →
      χ.comp (algebraMap _ _) = ν.toRingHom.comp y.appTop.hom →
      ∀ (J₁ : Ideal Γ(W.P, ⊤)) (J₂ : Ideal Γ(V.P, ⊤))
        (φ : doubleExtRees J₁ (RingHom.ker W.i.appTop.hom) →+* doubleExtRees M L)
        (ψ : doubleExtRees J₂ (RingHom.ker V.i.appTop.hom) →+* doubleExtRees M L),
      (∀ z d, (φ z).val.coeff d = (h ≫ a.ambient.ambientMap).appTop (z.val.coeff d)) →
      (∀ z d, (ψ z).val.coeff d = (h ≫ b.ambient.ambientMap).appTop (z.val.coeff d)) →
      ∀ (m₀ : M₁.carrier.val.obj (op x))
        (c₁ : Γ(W.i.conormal.obj, ⊤) →ₛₗ[(r ≫ pt W a).base.appTop.hom] Γ(x.base, ⊤)),
        (∃ y₁, δ.val.app (op x) y₁ = -(∑ i,
          (show (ringCatSheaf (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor
            X.X.isGroupoid)).obj.obj (op x) from c₁ (w i)) •
          (show M₁.carrier.val.obj (op x) from M₁.carrier.val.map (r ≫ pt W a).op (s i))) - m₀) →
        (∀ (g : Γ(W.i.ker.sheaf, ⊤)) (z : doubleExtRees J₁ (RingHom.ker W.i.appTop.hom)),
          z.val = AddMonoidAlgebra.single (0,1) (show Γ(W.P, ⊤) from W.i.ker.sheafι.app ⊤ g) →
          ν (c₁ (Scheme.Modules.Hom.app W.i.conormalObjIsoPullbackKer.inv ⊤
            (W.i.pullbackSections W.i.ker.sheaf ⊤ g))) = χ (φ z)) →
      ∃ c₂ : Γ(V.i.conormal.obj, ⊤) →ₛₗ[(r ≫ pt V b).base.appTop.hom] Γ(x.base, ⊤),
        (∃ y₂, δ.val.app (op x) y₂ = -(∑ i,
          (show (ringCatSheaf (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor
            X.X.isGroupoid)).obj.obj (op x) from c₂ (v i)) •
          (show M₁.carrier.val.obj (op x) from M₁.carrier.val.map (r ≫ pt V b).op (t i))) - m₀) ∧
        (∀ (g : Γ(V.i.ker.sheaf, ⊤)) (z : doubleExtRees J₂ (RingHom.ker V.i.appTop.hom)),
          z.val = AddMonoidAlgebra.single (0,1) (show Γ(V.P, ⊤) from V.i.ker.sheafι.app ⊤ g) →
          ν (c₂ (Scheme.Modules.Hom.app V.i.conormalObjIsoPullbackKer.inv ⊤
            (V.i.pullbackSections V.i.ker.sheaf ⊤ g))) = χ (ψ z)) := by
  have := W.isClosedImmersion
  have := V.isClosedImmersion
  have := C.isClosedImmersion
  intro pt x r hx H h y hy F _ ν M L χ hu hv' hχ J₁ J₂ φ ψ hφ hψ m₀ c₁ h₁ hc
  obtain ⟨u₀, eval⟩ := regularSpecialization_secondFunctional C.i h y r.base hy ν M χ hu hv' hχ
  let pull (D : RelativeConeEmbeddingChart p.left)
      (q : NormalSheafChartChange p.left coneSchemeMapComp C D) :
      letI := D.isClosedImmersion
      Γ(D.i.conormal.obj, ⊤) →ₛₗ[(r ≫ pt D q).base.appTop.hom] Γ(x.base, ⊤) := by
    have := D.isClosedImmersion
    refine { toFun := fun z => u₀ (Scheme.Modules.Hom.app
              (conormalSquareMap q.ambient.commutingSquare) ⊤
              (q.ambient.chartMap.pullbackSections D.i.conormal.obj ⊤ z))
             map_add' := by intros; simp only [map_add]
             map_smul' := ?_ }
    intro k z
    have hb' : (r ≫ pt D q).base = r.base ≫ q.ambient.chartMap := by
      change r.base ≫ 𝟙 C.U ≫ (schemeStackHomT C.U (𝟙 C.U ≫ q.ambient.chartMap)).base = _
      rw [schemeStackHomT_base, Category.id_comp, Category.id_comp]
    rw [map_smulₛₗ]
    refine (congrArg u₀ (Scheme.Modules.Hom.app_smul (U := ⊤)
      (conormalSquareMap q.ambient.commutingSquare) (q.ambient.chartMap.appTop k)
      (q.ambient.chartMap.pullbackSections D.i.conormal.obj ⊤ z))).trans ?_
    rw [map_smulₛₗ, hb']
    rfl
  have eq : c₁ = pull W a := by
    obtain ⟨e, -, he⟩ := regularSpecialization_conormalSections W.i
    apply LinearMap.ext
    intro z
    obtain ⟨z,rfl⟩ := e.surjective z
    obtain ⟨j,rfl⟩ := Ideal.toCotangent_surjective _ z
    rw [he]
    apply ν.injective
    let g := W.i.ker.sectionMk j
      ((Scheme.IdealSheafData.sections_eq_ideal W.i.ker ⟨⊤, isAffineOpen_top W.P⟩).ge j.property)
    let k : Γ(W.P, ⊤) := W.i.ker.sheafι.app ⊤ g
    have hk : k ∈ RingHom.ker W.i.appTop.hom := by
      rw [W.i.ker_appTop_eq_ideal_ker, ← W.i.ker.sections_eq_ideal]
      exact W.i.ker.sheafι_app_mem ⊤ g
    let z := mono J₁ (RingHom.ker W.i.appTop.hom) (0,1) k (by simp [hk])
    have hz := mono_val J₁ (RingHom.ker W.i.appTop.hom) (0,1) k (by simp [hk])
    exact (hc g z hz).trans (eval W.i a.ambient.ambientMap a.ambient.chartMap
      a.ambient.commutingSquare J₁ φ hφ g z hz).symm
  refine ⟨pull V b, ?_, eval V.i b.ambient.ambientMap b.ambient.chartMap
    b.ambient.commutingSquare J₂ ψ hψ⟩
  obtain ⟨y₁, hy₁⟩ := h₁
  rw [eq] at hy₁
  obtain ⟨z,hz⟩ := regularSpecialization_frameDifference hX hB p E M₁ M₀ δ P b₀ b₁ hb
    W V C a b n m w s v t hw hv x r u₀
  refine ⟨y₁ + z, ?_⟩
  rw [map_add, hy₁, hz]
  dsimp only [pull, pt, LinearMap.coe_mk, AddHom.coe_mk]
  abel

end HodgeAtoms.Stack
