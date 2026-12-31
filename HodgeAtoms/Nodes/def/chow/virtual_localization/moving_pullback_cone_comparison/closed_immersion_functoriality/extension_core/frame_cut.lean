module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.polynomial_test
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.first_scalar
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
set_option backward.isDefEq.respectTransparency false in
/-- The terminal polynomial coordinates of a conormal frame cut out the
normalized cone on every scheme mapping into the framed chart. -/
theorem coneSpecialization_frameCut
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

    {G σ : Type} [CommRing G] [Fintype σ] (idx : Fin n ≃ σ)
    (b : Module.Basis σ Γ(c.U, ⊤) (W.M₁.carrier.val.obj (op c.point)))
    (hw : IsConormalFrame hX.1 hB.1 E.presentation (E.resolution.d (-1) 0)
      (ι.hom ≫ E.morphism) W.M₁ W.dualIso₁ c w (fun i => b (idx i))) :
    let R := Γ(c.P, ⊤)
    ∀ (I : Ideal R) (_ : c.i.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩ = I)
    (α : σ → R) (_ : I = Ideal.span (Set.range α))
    (π : I.extendedReesAlgebra →+* G) (_ : Function.Surjective π)
    (_ : RingHom.ker π = Ideal.span {tInv I})
    (f : MvPolynomial σ (R ⧸ I) →+* G)
    (_ : ∀ a, f (MvPolynomial.C (Ideal.Quotient.mk I a)) = π (algebraMap R _ a))
    (_ : ∀ i z, tInv I * z = algebraMap R _ (α i) → f (MvPolynomial.X i) = π z)
    (t : StackInGroupoids.Hom (schemeStack (Spec (.of (MvPolynomial σ (R ⧸ I))))) W.V₁.total)
    (a : SmoothAtlas B.X.toSchPseudofunctor)

    (e : R ⧸ I ≃+* Γ(c.U, ⊤)) (_ : ∀ x, e (Ideal.Quotient.mk I x) = c.i.appTop x)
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
      ∀ (Y : Scheme.{0}) (y : Y ⟶ Spec (.of (MvPolynomial σ (R ⧸ I)))),
        D.objects.prop ⟨op Y⟩ ((t.app ⟨op Y⟩).toFunctor.obj ⟨⟨y⟩⟩) ↔
          ∃ b : Y ⟶ Spec (.of G), b ≫ Spec.map (CommRingCat.ofHom f) = y := by

  intro R I hi α ha π sur ker f fc fx t a e he k kb inj ev
  let := c.isClosedImmersion
  intro s v hv hw' V d hd tan
  let J := c.i.ker.ideal ⟨⊤,isAffineOpen_top c.P⟩
  let r := fun i => (⟨c.i.ker.sheafι.app ⊤ (v i), (pow_one J).ge
    ((Scheme.IdealSheafData.sections_eq_ideal _ ⟨⊤,isAffineOpen_top c.P⟩).le
      (c.i.ker.sheafι_app_mem ⊤ (v i)))⟩ : ↥(J ^ 1))
  refine coneSpecialization_polynomialTest hX hB p E W ι D crit c n w s hw idx (RingEquiv.refl R) I
    (by change Ideal.map (RingHom.id _) _ = _; rw [Ideal.map_id]; exact hi)
    α ha π sur ker f fc fx t a r hv ?_ V d hd ?_ ?_
  · intro i
    rw [hw']
    exact congrArg (fun q => Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.inv ⊤
      (c.i.pullbackSections c.i.ker.sheaf ⊤ q)) (c.i.ker.sectionMk_sheafι_app (v (idx i))).symm
  · intro z ψ hz T O F
    refine ⟨?_,tan z ψ⟩
    let g := fun u : σ → Γ(z.base, ⊤) => ∑ i, u i •
      (show W.M₁.carrier.val.obj (op z) from W.M₁.carrier.val.map ψ.op (b i))
    have eq (u : Fin n → Γ(T.left, ⊤)) : F u = g (u ∘ idx.symm) := by
      unfold g
      rw [← idx.sum_comp]
      simp only [Function.comp_apply,idx.symm_apply_apply]
      rfl
    intro u v huv
    have h := inj z ψ ((eq u).symm.trans (huv.trans (eq v)))
    funext i
    simpa using congrFun h (idx i)
  · intro Y hY y z x u
    obtain ⟨l,hl⟩ := exists_schemePointObject_arrow_of_iso t z.fiber y ⟨Iso.refl _⟩
    let γ := (map W.V₁.proj).map l
    have hy : γ.base = y := hl
    have : IsAffine x.base := hY
    refine ⟨γ ≫ k,?_,?_⟩
    · intro a
      change ((γ.base ≫ k.base) ≫ c.i).appTop a = _
      rw [Category.assoc]
      rw [hy,Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,
        CommRingCat.comp_apply,← he]
      exact congrArg y.appTop (coneSpecialization_firstScalar (σ := σ) e k.base kb (Ideal.Quotient.mk I a))
    · refine (W.V₁.universal.2 l.op).symm.trans ((ev γ).trans ?_)
      rw [hy]
      congr 1
      exact (idx.sum_comp _).symm
end HodgeAtoms.Stack
