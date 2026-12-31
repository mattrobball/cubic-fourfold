module
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_restriction
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.rees_span
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.closed_factor
public section

open Ideal.extendedReesAlgebra AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
open LaurentPolynomial
set_option backward.isDefEq.respectTransparency false in
/-- On either polynomial axis, membership in the normalized cone on any
test scheme is factorization through the polynomial special fibre.
The coordinate indexing may be empty or a disjoint sum. -/
theorem coneSpecialization_polynomialTest
    {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
    (W : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (ι : DerivedCategory.Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ)
        (i₀ := -1) (i₁ := 0) (E.resolution.d (-1) 0) (by decide)) ≅
      DerivedCategory.Q.obj E.resolution)
    (D : ClosedSubstack W.V₁.total)
    (crit : ∀ (Good : ∀ (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → W.M₁.carrier.val.obj (op c.point)), Prop)
        (_ : ∀ c n w s, Good c n w s → IsConormalFrame hX.1 hB.1 E.presentation (E.resolution.d (-1) 0) (ι.hom ≫ E.morphism) W.M₁ W.dualIso₁ c w s)
        (_ : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
        (y : W.V₁.total.toSchPseudofunctor.CoGrothendieck),
        D.objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve W.δ Good ((Pseudofunctor.CoGrothendieck.map W.V₁.proj).obj y) (W.V₁.universal.1 (op y)) ∈
            Scheme.fppfTopology y.base)
    (c : RelativeConeEmbeddingChart p.left) [IsAffine c.U] [IsAffine c.P] (n : ℕ)
    (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
    (s : Fin n → W.M₁.carrier.val.obj (op c.point))
    (hw : IsConormalFrame hX.1 hB.1 E.presentation (E.resolution.d (-1) 0)
      (ι.hom ≫ E.morphism) W.M₁ W.dualIso₁ c w s)
    {R G σ : Type} [CommRing R] [CommRing G] (idx : Fin n ≃ σ)
    (k : Γ(c.P, ⊤) ≃+* R) (I : Ideal R)
    (hk : (c.i.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩).map k.toRingHom = I)
    (α : σ → R) (ha : I = Ideal.span (Set.range α))
    (π : I.extendedReesAlgebra →+* G) (sur : Function.Surjective π)
    (ker : RingHom.ker π = Ideal.span {tInv I})
    (f : MvPolynomial σ (R ⧸ I) →+* G)
    (fc : ∀ a, f (MvPolynomial.C (Ideal.Quotient.mk I a)) = π (algebraMap R _ a))
    (fx : ∀ i z, tInv I * z = algebraMap R _ (α i) → f (MvPolynomial.X i) = π z)
    (t : StackInGroupoids.Hom (schemeStack (Spec (.of (MvPolynomial σ (R ⧸ I))))) W.V₁.total)
    (a : SmoothAtlas B.X.toSchPseudofunctor) :
    letI := c.isClosedImmersion
    let J := c.i.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩
    ∀ (r : σ → ↥(J ^ 1)) (_ : ∀ i, k (r i) = α i)
      (_ : ∀ i, w i = Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.inv ⊤
        (c.i.pullbackSections c.i.ker.sheaf ⊤ (c.i.ker.sectionMk (r (idx i)).val
          ((Scheme.IdealSheafData.sections_eq_ideal c.i.ker ⟨⊤, isAffineOpen_top c.P⟩).ge
            ((pow_one J).le (r (idx i)).property)))))
      (V : QuasicoherentSheaf c.U) (d : c.i.conormal.obj ⟶ V.obj)
      (_ : IsChartCotangentDifferential hB.1 a c V.obj d)
      (_ : ∀ (z : X.X.toSchPseudofunctor.CoGrothendieck) (ψ : z ⟶ c.point) [IsAffine z.base],
        let T := Over.mk (c.pointBase ψ)
        let O := (ringCatSheaf (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid)).obj.obj (op z)
        let F := fun u : Fin n → Γ(T.left, ⊤) => ∑ i, (show O from u i) •
          (show W.M₁.carrier.val.obj (op z) from W.M₁.carrier.val.map ψ.op (s i))
        Function.Injective F ∧ ∀ b, ∃ v : (Scheme.Modules.pullback T.hom).obj V.obj ⟶ 𝟙_ T.left.Modules,
          W.δ.val.app (op z) b = F (fun i =>
            ((Scheme.Modules.pullback T.hom).map d ≫ v).app ⊤
              (T.hom.pullbackSections c.i.conormal.obj ⊤ (w i))))
      (_ : ∀ (Y : Scheme.{0}) [IsAffine Y] (y : Y ⟶ Spec (.of (MvPolynomial σ (R ⧸ I)))),
        let z : W.V₁.total.toSchPseudofunctor.CoGrothendieck :=
          ⟨Y, (t.app ⟨op Y⟩).toFunctor.obj ⟨⟨y⟩⟩⟩
        let x := (Pseudofunctor.CoGrothendieck.map W.V₁.proj).obj z
        let u := ((Scheme.ΓSpecIso (.of (MvPolynomial σ (R ⧸ I)))).inv ≫ y.appTop).hom
        ∃ φ : x ⟶ c.point,
          (∀ a, (φ.base ≫ c.i).appTop a = u (MvPolynomial.C (Ideal.Quotient.mk I (k a)))) ∧
          W.V₁.universal.1 (op z) =
            -(∑ i, (show (ringCatSheaf (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor
              X.X.isGroupoid)).obj.obj (op x) from u (MvPolynomial.X (idx i))) •
              (show W.M₁.carrier.val.obj (op x) from W.M₁.carrier.val.map φ.op (s i)))),
      ∀ (Y : Scheme.{0}) (y : Y ⟶ Spec (.of (MvPolynomial σ (R ⧸ I)))),
        D.objects.prop ⟨op Y⟩ ((t.app ⟨op Y⟩).toFunctor.obj ⟨⟨y⟩⟩) ↔
          ∃ b : Y ⟶ Spec (.of G), b ≫ Spec.map (CommRingCat.ofHom f) = y := by
  let := c.isClosedImmersion
  intro J r hr hw' V d hd tan ev
  have mem (i : σ) : α i ∈ I := by rw [ha]; exact Ideal.subset_span (Set.mem_range_self i)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨z, rfl⟩ := sur y
    refine coneSpecialization_reesSpan I _ ha (f.range.comap π) (fun a => ⟨_, fc a⟩)
      ⟨0, (map_zero f).trans (RingHom.mem_ker.mp (by rw [ker]; exact Ideal.mem_span_singleton_self _)).symm⟩ ?_ z
    rintro _ ⟨i,rfl⟩
    let x : I.extendedReesAlgebra := ⟨C (α i) * T 1,
      Ideal.C_mul_T_mem_extendedReesAlgebra_iff.mpr (by simpa using mem i)⟩
    have hx : tInv I * x = algebraMap R _ (α i) := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, coe_tInv, Subalgebra.coe_algebraMap, ← C_eq_algebraMap]
      change T (-1 : ℤ) * (C (α i) * T 1) = C (α i)
      rw [mul_left_comm, ← T_add, neg_add_cancel, T_zero, mul_one]
    exact ⟨x, ⟨_, fx i x hx⟩, hx⟩
  apply regularSpecialization_closedFactor (X := bundleTotalSpace (W := X) hX.1 W.V₁) D t
    (Spec.map (CommRingCat.ofHom f))
  intro Y hY y
  let z : W.V₁.total.toSchPseudofunctor.CoGrothendieck :=
    ⟨Y, (t.app ⟨op Y⟩).toFunctor.obj ⟨⟨y⟩⟩⟩
  let x := (Pseudofunctor.CoGrothendieck.map W.V₁.proj).obj z
  let _ : IsAffine x.base := hY
  obtain ⟨φ, hh, hm⟩ := ev Y y
  exact (coneSpecialization_frameTest hX hB p E W ι D crit c n w s hw z φ).trans
    (coneSpecialization_frameRestriction hB.1 a c w W.δ s idx k I hk α mem π sur ker f hf fc fx
      (x := x) φ (W.V₁.universal.1 (op z)) y r hr hw' hh V d hd hm tan)
end HodgeAtoms.Stack
