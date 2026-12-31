module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.field_second
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.field_first
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_symbol
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.point_square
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
/-- Matched marked evaluations satisfy both symbol equations and the scalar
identities required to lift through the stabilized overlap. -/
theorem regularSpecialization_fieldEval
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
      {H : Scheme.{0}} [IsAffine H] (h : H ⟶ C.P) (y : x.base ⟶ H) (_hy : y ≫ h = r.base ≫ C.i)
      {F : Type} [Field F] (ν : Γ(x.base, ⊤) ≃+* F) (M : Ideal Γ(H, ⊤)),
      let L := RingHom.ker (Limits.pullback.fst h C.i).appTop.hom
      W.I.map (h ≫ a.ambient.ambientMap).appTop.hom = M →
      V.I.map (h ≫ b.ambient.ambientMap).appTop.hom = M →
      ∀
        (φ : doubleExtRees W.I (RingHom.ker W.W.i.appTop.hom) →+* doubleExtRees M L)
        (ψ : doubleExtRees V.I (RingHom.ker V.W.i.appTop.hom) →+* doubleExtRees M L),
      (∀ z d, (φ z).val.coeff d = (h ≫ a.ambient.ambientMap).appTop (z.val.coeff d)) →
      (∀ z d, (ψ z).val.coeff d = (h ≫ b.ambient.ambientMap).appTop (z.val.coeff d)) →
      ∀ (α : doubleExtRees W.I (RingHom.ker W.W.i.appTop.hom) →+* doubleExtRees W.A W.G),
      (∀ z d, (α z).val.coeff d = MvPolynomial.C (z.val.coeff d)) →
      ∀ (ρ : (doubleExtRees W.A W.G ⧸ Ideal.span {u W.A W.G, v W.A W.G}) →+* F),
      ∀ (z₂ : (V.A.AssociatedGraded ⊗[MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)] V.G.AssociatedGraded) →+* F)
        (m₀ : M₁.carrier.val.obj (op x)) {o : D.total.X.toSchPseudofunctor.CoGrothendieck}
        (θ : (Pseudofunctor.CoGrothendieck.map D.projection.left).obj o ⟶
          (Pseudofunctor.CoGrothendieck.map t.left).obj ((Pseudofunctor.CoGrothendieck.map p.left).obj x)) [IsIso θ.base],
      SpecializationFrameEvaluation W δ (r ≫ pt W.W a) m₀ θ ν
        (ρ.comp (tensorToQuot W.A W.G).toRingHom) →
      SpecializationFrameEvaluation V δ (r ≫ pt V.W b) m₀ θ ν z₂ →
      let s₂ := fun d : Γ(V.W.P, ⊤) =>
        if hd : MvPolynomial.C d ∈ V.G ^ 1 then
          z₂ ((1 : V.A.AssociatedGraded) ⊗ₜ[MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)]
            Ideal.AssociatedGraded.mk V.G 1 ⟨MvPolynomial.C d, hd⟩) else 0
      let z := (ρ.comp (Ideal.Quotient.mk _)).comp α
      let Y₀ := ν.toRingHom.comp y.appTop.hom
      z.comp (algebraMap _ _) = Y₀.comp (h ≫ a.ambient.ambientMap).appTop.hom ∧
      (∀ d, z₂ (algebraMap (MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)) V.A.AssociatedGraded (MvPolynomial.C d)
        ⊗ₜ[MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)] (1 : V.G.AssociatedGraded)) =
        Y₀ ((h ≫ b.ambient.ambientMap).appTop d)) ∧
      z (u _ _) = 0 ∧ z (doubleExtRees.v _ _) = 0 ∧
      ∀ χ : doubleExtRees M L →+* F, χ.comp φ = z → χ.comp (algebraMap _ _) = Y₀ →
      (∀ d ∈ V.I, ∀ w : doubleExtRees V.I (RingHom.ker V.W.i.appTop.hom),
        w.val = AddMonoidAlgebra.single (1,0) d → χ (ψ w) =
          if hd : MvPolynomial.C d ∈ V.A ^ 1 then
            z₂ (Ideal.AssociatedGraded.mk V.A 1 ⟨MvPolynomial.C d,hd⟩ ⊗ₜ[MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)]
              (1 : V.G.AssociatedGraded)) else 0) ∧
      ∃ τ : Γ(V.Ω, ⊤) →ₛₗ[(r.base ≫ b.ambient.chartMap).appTop.hom] Γ(x.base, ⊤),
        ∀ d : Γ(V.W.i.ker.sheaf, ⊤), ∀ w : doubleExtRees V.I (RingHom.ker V.W.i.appTop.hom),
          w.val = AddMonoidAlgebra.single (0,1) (show Γ(V.W.P, ⊤) from V.W.i.ker.sheafι.app ⊤ d) →
          s₂ (show Γ(V.W.P, ⊤) from V.W.i.ker.sheafι.app ⊤ d) - χ (ψ w) =
            ν (τ (Scheme.Modules.Hom.app V.δ ⊤ (Scheme.Modules.Hom.app V.W.i.conormalObjIsoPullbackKer.inv ⊤
              (V.W.i.pullbackSections V.W.i.ker.sheaf ⊤ d)))) := by
  have := W.W.isClosedImmersion
  have := V.W.isClosedImmersion
  have := C.isClosedImmersion
  intro pt x r _ H _ h y hy F _ ν M L ef eg φ ψ cφ cψ α cα ρ z₂ m₀ o θ _ ew ev s₂ z Y₀
  obtain ⟨hu,hv',hs,-⟩ :=
    regularSpecialization_frameSymbol W.I _ W.A W.G MvPolynomial.C α cα ρ
  have sq (Z : RelativeConeEmbeddingChart p.left)
      (q : NormalSheafChartChange p.left coneSchemeMapComp C Z) :
      (r ≫ pt Z q).base ≫ Z.i = y ≫ h ≫ q.ambient.ambientMap := by
    have ep : (pt Z q).base = q.ambient.chartMap := (regularSpecialization_pointSquare C Z q).1
    change (r.base ≫ (pt Z q).base) ≫ Z.i = _
    rw [ep,Category.assoc,← q.ambient.commutingSquare,← Category.assoc,← hy,Category.assoc]
  refine ⟨?_,?_,hu,hv',?_⟩
  · apply RingHom.ext
    intro d
    refine (hs d).trans ((ew.scalar d).trans ?_)
    rw [sq,Scheme.Hom.comp_appTop]
    rfl
  · intro d
    rw [ev.scalar,sq,Scheme.Hom.comp_appTop]
    rfl
  intro χ eq hχ
  have vanish (d : ℤ × ℤ) (w : doubleExtRees W.I (RingHom.ker W.W.i.appTop.hom))
      (v : doubleExtRees M L) (hw : w.val = AddMonoidAlgebra.single d 1)
      (hv : v.val = AddMonoidAlgebra.single d 1) (hz : z w = 0) : χ v = 0 := by
    have e : φ w = v := by
      apply Subtype.ext
      ext i : 2
      rw [cφ,hw,hv]
      by_cases hd : d = i <;> simp [AddMonoidAlgebra.coeff_single,hd]
    rw [← e]
    exact (DFunLike.congr_fun eq w).trans hz
  exact ⟨regularSpecialization_fieldFirst W V δ C a b r h y hy M ef eg φ ψ α cφ cψ cα
    ν ρ z₂ m₀ θ ew ev χ eq hχ,
    regularSpecialization_fieldSecond hX hB p E M₁ M₀ δ P b₀ b₁ hb W V C a b hw hv x r h y hy ν M χ
      (vanish _ _ _ (u_val _ _) (u_val _ _) hu) (vanish _ _ _ (v_val _ _) (v_val _ _) hv')
      hχ φ ψ cφ cψ α cα ρ eq z₂ m₀ θ ew ev⟩
end HodgeAtoms.Stack
