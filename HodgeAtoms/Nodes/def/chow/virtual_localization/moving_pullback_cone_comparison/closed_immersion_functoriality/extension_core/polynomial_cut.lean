module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_cut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.chart_points
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public section
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open Ideal.extendedReesAlgebra AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
open LaurentPolynomial
-- The scalar actions on big-site sections require unfolding the chart structure sheaf.
set_option backward.isDefEq.respectTransparency false in
/-- On a chart with the prescribed generating equations the associated graded
map tests membership in the cone for any polynomial bundle coordinates. -/
theorem coneSpecialization_polynomialCut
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

    {σ : Type} [Fintype σ] (idx : Fin n ≃ σ)
    (b : Module.Basis σ Γ(c.U, ⊤) (W.M₁.carrier.val.obj (op c.point)))
    (hw : IsConormalFrame hX.1 hB.1 E.presentation (E.resolution.d (-1) 0)
      (ι.hom ≫ E.morphism) W.M₁ W.dualIso₁ c w (fun i => b (idx i))) :
    let R := Γ(c.P, ⊤)
    ∀ (I : Ideal R) (_ : c.i.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩ = I)
    (α : σ → R) (_ : I = Ideal.span (Set.range α))
    (a : SmoothAtlas B.X.toSchPseudofunctor)

    (e : R ⧸ I ≃+* Γ(c.U, ⊤)) (_ : ∀ x, e (Ideal.Quotient.mk I x) = c.i.appTop x),
    letI := c.isClosedImmersion
    let s := fun i => b (idx i)
    ∀ (v : σ → Γ(c.i.ker.sheaf, ⊤)) (_ : ∀ i, c.i.ker.sheafι.app ⊤ (v i) = α i)
      (_ : ∀ i, w i = Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.inv ⊤
        (c.i.pullbackSections c.i.ker.sheaf ⊤ (v (idx i))))
      (V : QuasicoherentSheaf c.U) (d : c.i.conormal.obj ⟶ V.obj)
      (_ : IsChartCotangentDifferential hB.1 a c V.obj d)
      (_ : ∀ (z : X.X.toSchPseudofunctor.CoGrothendieck) (ψ : z ⟶ c.point) [IsAffine z.base],
        let T := Over.mk (c.pointBase ψ)
        let O := (ringCatSheaf (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid)).obj.obj (op z)
        let F := fun u : Fin n → Γ(T.left, ⊤) => ∑ i, (show O from u i) •
          (show W.M₁.carrier.val.obj (op z) from W.M₁.carrier.val.map ψ.op (s i))
        ∀ b, ∃ v : (Scheme.Modules.pullback T.hom).obj V.obj ⟶ 𝟙_ T.left.Modules,
          W.δ.val.app (op z) b = F (fun i =>
            ((Scheme.Modules.pullback T.hom).map d ≫ v).app ⊤
              (T.hom.pullbackSections c.i.conormal.obj ⊤ (w i)))),
    let test := fun (G : Type) [CommRing G] (π : I.extendedReesAlgebra →+* G) =>
    ∀ (f : MvPolynomial σ (R ⧸ I) →+* G)
    (_ : ∀ a, f (MvPolynomial.C (Ideal.Quotient.mk I a)) = π (algebraMap R _ a))
    (_ : ∀ i z, tInv I * z = algebraMap R _ (α i) → f (MvPolynomial.X i) = π z)
    (t : StackInGroupoids.Hom (schemeStack (Spec (.of (MvPolynomial σ (R ⧸ I))))) W.V₁.total)
    (k : (map W.V₁.proj).obj (schemePointObject t) ⟶ c.point)
    (_ : k.base = Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫
      Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ c.U.isoSpec.inv)
    (_ : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (φ : x ⟶ c.point) [IsAffine x.base],
      Function.Injective (fun v : σ → Γ(x.base, ⊤) =>
        ∑ i, v i • (show W.M₁.carrier.val.obj (op x) from W.M₁.carrier.val.map φ.op (b i))))
    (_ : ∀ {x : X.X.toSchPseudofunctor.CoGrothendieck} [IsAffine x.base]
      (γ : x ⟶ (map W.V₁.proj).obj (schemePointObject t)),
      W.M₁.carrier.val.map γ.op (W.V₁.universal.1 (op (schemePointObject t))) =
        -(∑ i, γ.base.appTop ((Scheme.ΓSpecIso (.of (MvPolynomial σ (R ⧸ I)))).inv (MvPolynomial.X i)) •
          (show W.M₁.carrier.val.obj (op x) from W.M₁.carrier.val.map (γ ≫ k).op (b i)))),
      ∀ (Y : Scheme.{0}) (y : Y ⟶ Spec (.of (MvPolynomial σ (R ⧸ I)))),
        D.objects.prop ⟨op Y⟩ ((t.app ⟨op Y⟩).toFunctor.obj ⟨⟨y⟩⟩) ↔
          ∃ b : Y ⟶ Spec (.of G), b ≫ Spec.map (CommRingCat.ofHom f) = y
    test I.AssociatedGraded (toAssociatedGraded I).toRingHom := by
  intro R I hi α ha a e he s v hv hw' V d hd tan test
  suffices ∀ (G : Type) [CommRing G] (π : I.extendedReesAlgebra →+* G), Function.Surjective π →
      RingHom.ker π = Ideal.span {tInv I} → test G π from
    this _ _ (toAssociatedGraded_surjective I) (ker_toAssociatedGraded I)
  intro G _ π sur ker f fc fx t k kb inj ev
  exact coneSpecialization_frameCut (G := G) hX hB p E W ι D crit c n w idx b hw
    I hi α ha π sur ker f fc fx t a e he
    k kb inj ev v hv hw' V d hd tan
end HodgeAtoms.Stack
