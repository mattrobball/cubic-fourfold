module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_shrink
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.tangent_shrink
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option cleanup.letToHave false in
/-- Pointwise restriction of both lists preserves the conormal frame and tangent condition. -/
theorem coneSpecialization_transportFrameTangent
    {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
    (W : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (ι : DerivedCategory.Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ)
        (i₀ := -1) (i₁ := 0) (E.resolution.d (-1) 0) (by decide)) ≅
      DerivedCategory.Q.obj E.resolution)
    (c : RelativeConeEmbeddingChart p.left) [IsAffine c.U] [IsAffine c.P] (n : ℕ)
    (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
    (s : Fin n → W.M₁.carrier.val.obj (op c.point))
    (hw : IsConormalFrame hX.1 hB.1 E.presentation (E.resolution.d (-1) 0)
      (ι.hom ≫ E.morphism) W.M₁ W.dualIso₁ c w s)
    (c' : RelativeConeEmbeddingChart p.left) [IsAffine c'.U] [IsAffine c'.P]
    (sq : EmbeddingChartMorphism (g := 𝟙 X.X.toSchPseudofunctor) (i := 𝟙 B.X.toSchPseudofunctor)
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (a := X.X.toSchPseudofunctor) (b := B.X.toSchPseudofunctor) p.left ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (a := X.X.toSchPseudofunctor) (b := B.X.toSchPseudofunctor) p.left).symm) c c')
    [IsOpenImmersion sq.h] [IsOpenImmersion sq.r]
    (pb : IsPullback c'.i sq.h sq.r c.i) :
    letI := c.isClosedImmersion
    letI := c'.isClosedImmersion
    ∀ (w' : Fin n → Γ(c'.i.conormal.obj, ⊤))
      (s' : Fin n → W.M₁.carrier.val.obj (op c'.point)),
      (∀ i, sq.conormalSection (w i) = w' i) →
      (∀ i, s' i = W.M₁.carrier.val.map sq.pointMap.op (s i)) →
    (∃ (atlas : SmoothAtlas B.X.toSchPseudofunctor) (Ω : QuasicoherentSheaf c.U)
      (diff : c.i.conormal.obj ⟶ Ω.obj),
      IsChartCotangentDifferential hB.1 atlas c Ω.obj diff ∧
    ∀ (z : X.X.toSchPseudofunctor.CoGrothendieck) (ψ : z ⟶ c.point) [IsAffine z.base],
      let T := Over.mk (c.pointBase ψ)
      let O := (ringCatSheaf (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid)).obj.obj (op z)
      let F := fun u : Fin n → Γ(T.left, ⊤) => ∑ i, (show O from u i) •
        (show W.M₁.carrier.val.obj (op z) from W.M₁.carrier.val.map ψ.op (s i))
      ∀ b, ∃ v : (Scheme.Modules.pullback T.hom).obj Ω.obj ⟶ 𝟙_ T.left.Modules,
        W.δ.val.app (op z) b = F (fun i =>
          ((Scheme.Modules.pullback T.hom).map diff ≫ v).app ⊤
            (T.hom.pullbackSections c.i.conormal.obj ⊤ (w i)))) →
    IsConormalFrame hX.1 hB.1 E.presentation (E.resolution.d (-1) 0)
      (ι.hom ≫ E.morphism) W.M₁ W.dualIso₁ c'
      w' s' ∧
    (∃ (atlas : SmoothAtlas B.X.toSchPseudofunctor) (Ω : QuasicoherentSheaf c'.U)
      (diff : c'.i.conormal.obj ⟶ Ω.obj),
      IsChartCotangentDifferential hB.1 atlas c' Ω.obj diff ∧
    ∀ (z : X.X.toSchPseudofunctor.CoGrothendieck) (ψ : z ⟶ c'.point) [IsAffine z.base],
      let T := Over.mk (c'.pointBase ψ)
      let O := (ringCatSheaf (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid)).obj.obj (op z)
      let F := fun u : Fin n → Γ(T.left, ⊤) => ∑ i, (show O from u i) •
        (show W.M₁.carrier.val.obj (op z) from W.M₁.carrier.val.map ψ.op (s' i))
      ∀ b, ∃ v : (Scheme.Modules.pullback T.hom).obj Ω.obj ⟶ 𝟙_ T.left.Modules,
        W.δ.val.app (op z) b = F (fun i =>
          ((Scheme.Modules.pullback T.hom).map diff ≫ v).app ⊤
            (T.hom.pullbackSections c'.i.conormal.obj ⊤ (w' i)))) := by
  intro w' s' ew es ht
  rw [← funext ew, funext es]
  exact ⟨coneSpecialization_frameShrink hX hB p E W ι c n w s hw c' sq pb,
    coneSpecialization_tangentShrink hX hB p E W c c' sq pb n w s ht⟩

end HodgeAtoms.Stack
