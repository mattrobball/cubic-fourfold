module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.second_tangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.pair_base.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.tangent_iso
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.tangent_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCoefficients
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option cleanup.letToHave false in
/-- The tangent condition on a chart restricts to an open subchart,
using the restricted conormal sections and bundle sections. -/
theorem coneSpecialization_tangentShrink
    {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
    (W : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (c c' : RelativeConeEmbeddingChart p.left)
    (sq : EmbeddingChartMorphism (g := 𝟙 X.X.toSchPseudofunctor) (i := 𝟙 B.X.toSchPseudofunctor)
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (a := X.X.toSchPseudofunctor) (b := B.X.toSchPseudofunctor) p.left ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (a := X.X.toSchPseudofunctor) (b := B.X.toSchPseudofunctor) p.left).symm) c c')
    [IsOpenImmersion sq.h] [IsOpenImmersion sq.r]
    (_pb : IsPullback c'.i sq.h sq.r c.i)
    (n : ℕ) (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
    (s : Fin n → W.M₁.carrier.val.obj (op c.point)) :
    letI := c.isClosedImmersion
    letI := c'.isClosedImmersion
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
    (∃ (atlas : SmoothAtlas B.X.toSchPseudofunctor) (Ω : QuasicoherentSheaf c'.U)
      (diff : c'.i.conormal.obj ⟶ Ω.obj),
      IsChartCotangentDifferential hB.1 atlas c' Ω.obj diff ∧
    ∀ (z : X.X.toSchPseudofunctor.CoGrothendieck) (ψ : z ⟶ c'.point) [IsAffine z.base],
      let T := Over.mk (c'.pointBase ψ)
      let O := (ringCatSheaf (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid)).obj.obj (op z)
      let F := fun u : Fin n → Γ(T.left, ⊤) => ∑ i, (show O from u i) •
        (show W.M₁.carrier.val.obj (op z) from W.M₁.carrier.val.map ψ.op (W.M₁.carrier.val.map sq.pointMap.op (s i)))
      ∀ b, ∃ v : (Scheme.Modules.pullback T.hom).obj Ω.obj ⟶ 𝟙_ T.left.Modules,
        W.δ.val.app (op z) b = F (fun i =>
          ((Scheme.Modules.pullback T.hom).map diff ≫ v).app ⊤
            (T.hom.pullbackSections c'.i.conormal.obj ⊤ (sq.conormalSection (w i))))) := by
  let := c.isClosedImmersion
  let := c'.isClosedImmersion
  intro tan
  obtain ⟨a,V,d,hd,hv⟩ := tan
  obtain ⟨V',d',_,hd'⟩ := CotangentLocal.chartCoefficients hB.1 a c'
  have e := sq.c₂.symm ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) c'.toTarget)
  obtain ⟨j,hj⟩ := coneSpecialization_tangentIso hB.1 a c c' sq.h sq.r e sq.comm d d'.hom hd hd'
  refine ⟨a,V',d'.hom,hd',?_⟩
  intro z ψ _ T O F b
  obtain ⟨v,h⟩ := hv z (ψ ≫ sq.pointMap) b
  have base : c'.pointBase ψ ≫ sq.h = c.pointBase (ψ ≫ sq.pointMap) := by
    rw [← sq.pointMap_base]
    rfl
  obtain ⟨v',hv'⟩ := coneSpecialization_tangentValue sq.h (c'.pointBase ψ) _ base d d'.hom
    (conormalSquareMap sq.comm) j hj v
  refine ⟨v', h.trans ?_⟩
  dsimp only [F]
  apply Finset.sum_congr rfl
  intro i _
  erw [sq.conormalSection_def (w i), ← hv' (w i)]
  erw [op_comp, W.M₁.carrier.val.map_comp_apply sq.pointMap.op ψ.op (s i)]
  rfl
end HodgeAtoms.Stack
