module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.resolution_cone
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.cone_class
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

/-- Replacing the obstruction cone by the one read in the resolution coordinates
preserves its fundamental class and dimension. The comparison of resolutions
is the given identity on each of the two terms. -/
theorem coneSpecialization_normalizedInput
    {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
    (W : BehrendFantechiConeWitness hX hB p E r₁ r₀) :
    let V : StackOver (Spec (CommRingCat.of K)) := ⟨W.V₁.total, W.V₁.proj.vcomp X.toBase⟩
    let C : ClosedSubstack V.X := cast (congrArg (fun Y => ClosedSubstack (StackOver.X Y))
      W.bundleEq) (W.presentation.cone.subcone.inverseImage W.presentation.quotient.left)
    ∃ (κ : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
      (_ : κ.hom.f (-1) = (HomologicalComplex.doubleXIso₀ (E.resolution.d (-1) 0)
        (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) (by decide)).hom)
      (_ : κ.hom.f 0 = (HomologicalComplex.doubleXIso₁ (E.resolution.d (-1) 0)
        (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) (by decide) (by decide)).hom)
      (D : ClosedSubstack W.V₁.total),
      (∀ d : ℤ, d = b + (r₀ : ℤ) →
        closedSubstackFundamentalChowClass V W.bundle_geometry.1 C d =
          closedSubstackFundamentalChowClass V W.bundle_geometry.1 D d) ∧
      (∀ x : GeometricPoint (D.toStackOver V).X, HasDimensionAt (D.toStackOver V) x (b + (r₀ : ℤ))) ∧
      ∀ (Good : ∀ (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → W.M₁.carrier.val.obj (op c.point)), Prop)
        (_ : ∀ c n w s, Good c n w s → IsConormalFrame hX.1 hB.1 E.presentation (E.resolution.d (-1) 0) (DerivedCategory.Q.map κ.hom ≫ E.morphism) W.M₁ W.dualIso₁ c w s)
        (_ : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
        (y : W.V₁.total.toSchPseudofunctor.CoGrothendieck),
        D.objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve W.δ Good ((Pseudofunctor.CoGrothendieck.map W.V₁.proj).obj y) (W.V₁.universal.1 (op y)) ∈
            Scheme.fppfTopology y.base := by
  intro V C
  have := E.boundedAbove
  have := E.boundedBelow
  have hz : ∀ j : ℤ, j ≠ -1 → j ≠ 0 → Limits.IsZero (E.resolution.X j) := by
    intro j h₀ h₁
    by_cases h : j < -1
    · exact E.resolution.isZero_of_isStrictlyGE (-1) _ h
    · exact E.resolution.isZero_of_isStrictlyLE 0 _ (by omega)
  let d := E.resolution.d (-1) 0
  have rel : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
  have ne : (-1 : ℤ) ≠ 0 := by decide
  have out : ∀ j, (ComplexShape.up ℤ).Rel 0 j → 𝟙 _ ≫ E.resolution.d 0 j = 0 := by
    intro j h
    change (0 : ℤ) + 1 = j at h
    exact (hz j (by omega) (by omega)).eq_of_tgt _ _
  let g := HomologicalComplex.mkHomFromDouble (f := d) (K := E.resolution) rel ne
    (𝟙 _) (𝟙 _) (by rw [Category.id_comp, Category.comp_id]) out
  have h₀ : g.f (-1) = (HomologicalComplex.doubleXIso₀ d rel).hom := by
    simp only [g, HomologicalComplex.mkHomFromDouble_f₀, Category.comp_id]
  have h₁ : g.f 0 = (HomologicalComplex.doubleXIso₁ d rel ne).hom := by
    simp only [g, HomologicalComplex.mkHomFromDouble_f₁, Category.comp_id]
  have : ∀ j, IsIso (g.f j) := by
    intro j
    by_cases a : j = -1
    · subst j; rw [h₀]; infer_instance
    by_cases b : j = 0
    · subst j; rw [h₁]; infer_instance
    let e := (HomologicalComplex.isZero_double_X d rel j a b).iso (hz j a b)
    rw [show g.f j = e.hom from (hz j a b).eq_of_tgt _ _]
    infer_instance
  have := HomologicalComplex.Hom.isIso_of_components g
  obtain ⟨D, hc, hd, crit⟩ := coneSpecialization_resolutionCone hX hB p E W
    (DerivedCategory.Q.mapIso (asIso g))
  exact ⟨asIso g, h₀, h₁, D, coneSpecialization_coneClass hX hB p E W D hc, hd, crit⟩

end HodgeAtoms.Stack
