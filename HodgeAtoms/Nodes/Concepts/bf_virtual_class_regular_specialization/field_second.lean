module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_evaluation
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.second_equation
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_symbol
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack_hom_t.api

public section

open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HomologicalComplex

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

open scoped AlgebraicGeometry TensorProduct Classical

open HodgeAtoms.doubleExtRees

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Two evaluations representing the same class differ on second symbols by a tangent vector. -/
theorem regularSpecialization_fieldSecond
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
    {Y' Y : StackOver (Spec (.of K))} {i : StackOver.Hom Y' Y}
    {D : StackDeformationSpace i} {t : StackOver.Hom B Y}
    (W V : SpecializationFrame D t p.left hB.1 M₁)
    (C : RelativeConeEmbeddingChart p.left) [IsAffine C.P] [IsAffine C.U]
    (a : NormalSheafChartChange p.left coneSchemeMapComp C W.W)
    (b : NormalSheafChartChange p.left coneSchemeMapComp C V.W)
    (hw : IsConormalFrame hX.1 hB.1 E.presentation P.differential
      (P.iso.hom ≫ E.morphism) M₁ b₁ W.W W.w W.s)
    (hv : IsConormalFrame hX.1 hB.1 E.presentation P.differential
      (P.iso.hom ≫ E.morphism) M₁ b₁ V.W V.w V.s) :
    letI := W.W.isClosedImmersion
    letI := V.W.isClosedImmersion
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
      {F : Type} [Field F] (ν : Γ(x.base, ⊤) ≃+* F) (M : Ideal Γ(H, ⊤)),
      let L := RingHom.ker (Limits.pullback.fst h C.i).appTop.hom
      ∀ (χ : doubleExtRees M L →+* F), χ (u M L) = 0 → χ (doubleExtRees.v M L) = 0 →
      χ.comp (algebraMap _ _) = ν.toRingHom.comp y.appTop.hom →
      ∀
        (φ : doubleExtRees W.I (RingHom.ker W.W.i.appTop.hom) →+* doubleExtRees M L)
        (ψ : doubleExtRees V.I (RingHom.ker V.W.i.appTop.hom) →+* doubleExtRees M L),
      (∀ z d, (φ z).val.coeff d = (h ≫ a.ambient.ambientMap).appTop (z.val.coeff d)) →
      (∀ z d, (ψ z).val.coeff d = (h ≫ b.ambient.ambientMap).appTop (z.val.coeff d)) →
      ∀ (α : doubleExtRees W.I (RingHom.ker W.W.i.appTop.hom) →+* doubleExtRees W.A W.G),
      (∀ z d, (α z).val.coeff d = MvPolynomial.C (z.val.coeff d)) →
      ∀ (ρ : (doubleExtRees W.A W.G ⧸ Ideal.span {u W.A W.G, v W.A W.G}) →+* F),
      χ.comp φ = (ρ.comp (Ideal.Quotient.mk _)).comp α →
      ∀ (z₂ : (V.A.AssociatedGraded ⊗[MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)] V.G.AssociatedGraded) →+* F)
        (m₀ : M₁.carrier.val.obj (op x)) {o : D.total.X.toSchPseudofunctor.CoGrothendieck}
        (θ : (Pseudofunctor.CoGrothendieck.map D.projection.left).obj o ⟶
          (Pseudofunctor.CoGrothendieck.map t.left).obj ((Pseudofunctor.CoGrothendieck.map p.left).obj x)),
      SpecializationFrameEvaluation W δ (r ≫ pt W.W a) m₀ θ ν
        (ρ.comp (tensorToQuot W.A W.G).toRingHom) →
      SpecializationFrameEvaluation V δ (r ≫ pt V.W b) m₀ θ ν z₂ →
      let s₂ := fun d : Γ(V.W.P, ⊤) =>
        if hd : MvPolynomial.C d ∈ V.G ^ 1 then
          z₂ ((1 : V.A.AssociatedGraded) ⊗ₜ[MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)]
            Ideal.AssociatedGraded.mk V.G 1 ⟨MvPolynomial.C d, hd⟩) else 0
      ∃ τ : Γ(V.Ω, ⊤) →ₛₗ[(r.base ≫ b.ambient.chartMap).appTop.hom] Γ(x.base, ⊤),
        ∀ d : Γ(V.W.i.ker.sheaf, ⊤), ∀ w : doubleExtRees V.I (RingHom.ker V.W.i.appTop.hom),
          w.val = AddMonoidAlgebra.single (0,1) (show Γ(V.W.P, ⊤) from V.W.i.ker.sheafι.app ⊤ d) →
          s₂ (show Γ(V.W.P, ⊤) from V.W.i.ker.sheafι.app ⊤ d) - χ (ψ w) =
            ν (τ (Scheme.Modules.Hom.app V.δ ⊤ (Scheme.Modules.Hom.app V.W.i.conormalObjIsoPullbackKer.inv ⊤
              (V.W.i.pullbackSections V.W.i.ker.sheaf ⊤ d)))) := by
  have := W.W.isClosedImmersion
  have := V.W.isClosedImmersion
  have := C.isClosedImmersion
  have := W.aff
  have := V.aff
  have := W.affU
  have := V.affU
  intro pt x r hx H h y hy F hF ν M L χ hu hv' hχ φ ψ hφ hψ α hα ρ hρ z₂ m₀ o θ ew ev s₂
  obtain ⟨c, hc, ec, _⟩ := ew.conormal
  obtain ⟨c', _, ec', tangent⟩ := ev.conormal
  have symb := (regularSpecialization_frameSymbol W.I (RingHom.ker W.W.i.appTop.hom)
    W.A W.G MvPolynomial.C α hα ρ).2.2.2
  have trans := regularSpecialization_secondEquation hX hB p E M₁ M₀ δ P b₀ b₁ hb
    W.W V.W C a b W.n V.n W.w W.s V.w V.s hw hv x r h y hy ν M χ hu hv' hχ W.I V.I φ ψ hφ hψ m₀ c hc
  obtain ⟨d, hd, ed⟩ := trans (by
    intro g z hz
    obtain ⟨hg, eg⟩ := ec g
    exact eg.trans (((symb _ hg z hz).symm).trans (DFunLike.congr_fun hρ z).symm))
  obtain ⟨τ, hτ⟩ := tangent d hd
  have he : (r ≫ pt V.W b).base = r.base ≫ b.ambient.chartMap := by
    change r.base ≫ 𝟙 C.U ≫ (schemeStackHomT C.U (𝟙 C.U ≫ b.ambient.chartMap)).base = _
    rw [schemeStackHomT_base, Category.id_comp, Category.id_comp]
  rw [← he]
  refine ⟨τ, fun g w hw' => ?_⟩
  obtain ⟨hg, eg⟩ := ec' g
  unfold s₂
  rw [dite_eq_left hg, ← eg, ← ed g w hw', hτ g, map_sub]

end HodgeAtoms.Stack
