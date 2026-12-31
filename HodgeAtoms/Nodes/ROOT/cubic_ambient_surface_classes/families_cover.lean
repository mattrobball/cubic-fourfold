module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.surface_family_contains
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.cubic_geometry
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.fiber_realization
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.finite_type
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.flat_strata
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.Topology.KrullDimension.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry.Chow

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- A countable type `ι` indexes flat families of integral surfaces in the universal smooth
cubic covering every integral surface in every fiber: for every complex point `b` of the
smooth-cubic parameter scheme `B` and every point `D` of dimension two of the fiber `X_b`
(equivalently, every integral surface in `X_b`), some family contains `(b, D)`. -/
@[blueprint "cubic_surface_families_cover"]
theorem cubicSurfaceFamiliesCover :
    ∃ (ι : Type) (_ : Countable ι) (F : ι → CubicSurfaceFamily),
      ∀ (b : ComplexPoint (Over.mk
        («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
        (D : pointsOfDimension (pullback «def.parameter_space_of_cubics».2.2.2 b.left) 2),
        ∃ i, (F i).Contains b D := by
  classical
  let C := «def.parameter_space_of_cubics»
  let p := C.2.1.ι ≫ C.1.hom
  let π := C.2.2.2
  obtain ⟨hp, hq, hproper, hfp, a, ha, hclosed⟩ := cubicGeneratorAmbientGeometry
  let d (degrees : List ℕ) (j : Fin degrees.length) := degrees[j.val]
  let A (degrees : List ℕ) :=
    MvPolynomial (Σ j, {m : Fin 6 →₀ ℕ // m.degree = d degrees j}) ℂ
  let c (degrees : List ℕ) := Spec.map (CommRingCat.ofHom (algebraMap ℂ (A degrees)))
  let q (degrees : List ℕ) := pullback.fst p (c degrees)
  let W (degrees : List ℕ) : Over (pullback (q degrees) π) :=
    universalGeneratorIncidence p π a ha (d degrees)
  let f (degrees : List ℕ) := (W degrees).hom ≫ pullback.fst (q degrees) π
  letI : LocallyOfFiniteType p := hp
  letI : QuasiCompact p := hq
  letI : IsProper π := hproper
  letI : LocallyOfFinitePresentation π := hfp
  have strata (degrees : List ℕ) :=
    letI : IsClosedImmersion (W degrees).hom :=
      universalGeneratorIncidence_isClosedImmersion p π a ha (d degrees)
    let facts := universalGeneratorIncidence_finiteType p π a ha (d degrees)
    cubicGeneratorIncidence_flatStrata (q degrees) (W degrees).hom
      facts.1 facts.2.1 facts.2.2.1 facts.2.2.2
  choose count F r v hstrata hlift using strata
  refine ⟨Σ degrees : List ℕ, Fin (count degrees), inferInstance,
    fun k => F k.1 k.2, ?_⟩
  intro b D
  have hb : b.left ≫ p = 𝟙 _ := Over.w b
  have : IsClosedImmersion (pullback.fst π b.left ≫ a) := hclosed b.left hb
  let I := Scheme.IdealSheafData.vanishingIdeal
    (⟨closure {D.1}, isClosed_closure⟩ : TopologicalSpace.Closeds ↥(pullback π b.left))
  let j := I.subschemeι
  letI : IsIntegral I.subscheme :=
    Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure_singleton D.1
  have hj : Set.range j = closure {D.1} := by
    simp only [j, I, Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_mk]
  obtain ⟨degrees, t, e, ht, he, -⟩ :=
    universalGeneratorIncidence_realizes p π a ha b.left hb j
  have ht_over : t ≫ q degrees ≫ p = 𝟙 _ := by
    calc
      _ = b.left ≫ p := by rw [← Category.assoc, ht]
      _ = _ := hb
  have hInt : IsIntegral (pullback (f degrees) t) := IsIntegral.of_isIso e.inv
  have hdim : topologicalKrullDim ↥(pullback (f degrees) t) = 2 := by
    have home := (IsClosedImmersion.isClosedEmbedding j).isEmbedding.toHomeomorph
    calc
      _ = topologicalKrullDim ↥I.subscheme :=
        e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _
      _ = topologicalKrullDim ↥(Set.range j) := home.isHomeomorph.topologicalKrullDim_eq _
      _ = 2 := by
        rw [hj, ← TauCeti.height_eq_topologicalKrullDim_closure_singleton]
        obtain ⟨m, hm, hm₂⟩ := mem_pointsOfDimension.mp D.2
        have hm' : m = 2 := by omega
        rw [hm, hm']
        exact WithBot.coe_natCast 2
  obtain ⟨k, s, hs⟩ := hlift degrees t ht_over hInt hdim
  obtain ⟨-, hr, hcart, hv⟩ := hstrata degrees k
  let G := F degrees k
  let f' := G.i ≫ pullback.fst G.toB π
  have hpb : IsPullback (pullback.fst f' s ≫ v degrees k) (pullback.snd f' s)
      (f degrees) t := by
    simpa only [hs] using (IsPullback.of_hasPullback f' s).paste_horiz hcart
  let e' := hpb.isoPullback ≪≫ e
  have he' : e'.hom ≫ j ≫ pullback.fst π b.left =
      pullback.fst f' s ≫ G.i ≫ pullback.snd G.toB π := by
    simp only [e', Iso.trans_hom, Category.assoc, he]
    rw [← Category.assoc, hpb.isoPullback_hom_fst, Category.assoc, hv]
  refine ⟨⟨degrees, k⟩, s, ?_, ?_⟩
  · rw [hr, ← Category.assoc, hs, ht]
  · change pullback.fst π b.left ⁻¹'
      Set.range (pullback.fst f' s ≫ G.i ≫ pullback.snd G.toB π) = closure {D.1}
    have hrange : Set.range (e'.hom ≫ j ≫ pullback.fst π b.left) =
        Set.range (j ≫ pullback.fst π b.left) := by
      have hsurj : Function.Surjective e'.hom := e'.hom.homeomorph.surjective
      have hmap : ⇑(e'.hom ≫ j ≫ pullback.fst π b.left) = (j ≫ pullback.fst π b.left) ∘ e'.hom :=
        funext fun x => Scheme.Hom.comp_apply e'.hom (j ≫ pullback.fst π b.left) x
      rw [hmap]
      exact hsurj.range_comp _
    letI : Mono b.left := mono_of_mono_fac hb
    rw [← he', hrange]
    change pullback.fst π b.left ⁻¹' Set.range (pullback.fst π b.left ∘ j) = closure {D.1}
    rw [Set.range_comp, Set.preimage_image_eq _ (pullback.fst π b.left).injective, hj]

end HodgeAtoms
