module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import TauCeti.AlgebraicTopology.Singular.Additivity
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.Morse.Generic.Basic
import TauCeti.Geometry.Manifold.Morse.Inequalities
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.AlgebraicTopology.SingularHomology.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Ordinary-ℚ singular homology of the actual analytic complex points of a smooth, proper,
projective complex scheme is finite dimensional in every degree. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_betti_homology_finiteness.actual_betti_homology_finiteness_rawQ"]
theorem finiteDimensional_singularHomology_smoothProjectiveComplexPoint_rawQ
    (X : Over (Spec ↧ℂ))
    [IsProper X.hom] [IsProjective X.hom] [Smooth X.hom] :
    ∀ n : ℕ,
      FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
          (ModuleCat.of ℚ ℚ)).obj
            (TopCat.of (ComplexPoint X))).homology n) := by
  intro n
  classical
  have hpiece : ∀ (Y : Over (Spec ↧ℂ)), AlgebraicGeometry.IsIntegral Y.left → Smooth Y.hom → IsProjective Y.hom →
      FiniteDimensional ℚ
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
          (ModuleCat.of ℚ ℚ)).obj (TopCat.of (ComplexPoint Y))) := by
    intro Y hI hS hP
    obtain ⟨d, hd⟩ := Smooth.exists_smoothOfRelativeDimension Y.hom
    let E := Fin d → ℂ
    let : IsManifold 𝓘(ℝ, E) ∞ (ComplexPoint Y) :=
      IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ∞ (ComplexPoint Y))
    obtain ⟨f, hf⟩ := TauCeti.exists_isMorse (I := 𝓘(ℝ, E)) (M := ComplexPoint Y)
    exact TauCeti.IsMorse.finite_singularHomology (V := ModuleCat.of ℚ ℚ) hf n
  have hL : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hK : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have hN : AlgebraicGeometry.IsNoetherian X.left := {}
  have hopen : ∀ x : X.left, IsOpen (connectedComponent x) := by
    intro x
    rw [← isClosed_compl_iff]
    have hc : (connectedComponent x)ᶜ =
        ⋃₀ {Z ∈ irreducibleComponents X.left | Disjoint Z (connectedComponent x)} := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_sUnion, Set.mem_ofPred_eq]
      constructor
      · intro hy
        refine ⟨irreducibleComponent y,
          ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩, mem_irreducibleComponent⟩
        have h1 : irreducibleComponent y ⊆ connectedComponent y :=
          isIrreducible_irreducibleComponent.2.isPreconnected.subset_connectedComponent
            mem_irreducibleComponent
        have h2 : Disjoint (connectedComponent y) (connectedComponent x) :=
          connectedComponent_disjoint fun h => hy (h ▸ mem_connectedComponent)
        exact h2.mono_left h1
      · rintro ⟨Z, ⟨-, hZ⟩, hyZ⟩ hy
        exact Set.disjoint_left.mp hZ hyZ hy
    rw [hc, Set.sUnion_eq_biUnion]
    have hfin : {Z | Z ∈ irreducibleComponents X.left ∧ Disjoint Z (connectedComponent x)}.Finite :=
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset fun Z hZ => hZ.1
    exact hfin.isClosed_biUnion fun Z hZ => isClosed_of_mem_irreducibleComponents Z hZ.1
  have hdisc : DiscreteTopology (ConnectedComponents X.left) :=
    ConnectedComponents.discreteTopology_iff.mpr hopen
  have hfinC : Finite (ConnectedComponents X.left) := finite_of_compact_of_discrete
  let U : ConnectedComponents X.left → X.left.Opens := fun c =>
    ⟨ConnectedComponents.mk ⁻¹' {c},
      (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩
  have hUset : ∀ x : X.left,
      (U (ConnectedComponents.mk x) : Set X.left) = connectedComponent x :=
    fun x => connectedComponents_preimage_singleton
  have hY : ∀ c, AlgebraicGeometry.IsIntegral (ComplexPoint.openScheme X (U c)).left ∧
      Smooth (ComplexPoint.openScheme X (U c)).hom ∧
      IsProjective (ComplexPoint.openScheme X (U c)).hom := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    have hVset := hUset x
    generalize U (ConnectedComponents.mk x) = V at hVset ⊢
    have hrange : Set.range V.ι = connectedComponent x := by
      rw [Scheme.Opens.range_ι, hVset]
    have hS : Smooth (V.ι ≫ X.hom) := inferInstance
    have hne : Nonempty V.toScheme :=
      ⟨⟨x, by rw [← SetLike.mem_coe, hVset]; exact mem_connectedComponent⟩⟩
    have hconn : ConnectedSpace V.toScheme := by
      have hpre : _root_.IsPreconnected (Set.univ : Set V.toScheme) := by
        have := isPreconnected_connectedComponent (x := x)
        rw [← hrange, ← Set.image_univ] at this
        exact V.isOpenEmbedding.isInducing.isPreconnected_image.mp this
      exact { isPreconnected_univ := hpre, toNonempty := hne }
    have hirr := irreducibleSpace_of_smooth_connectedSpace (K := ℂ) (X := V.toScheme)
      (V.ι ≫ X.hom)
    have hred := isReduced_of_smooth (V.ι ≫ X.hom)
    have hint : AlgebraicGeometry.IsIntegral V.toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
    refine ⟨hint, hS, ?_⟩
    obtain ⟨P⟩ := (inferInstance : IsProjective X.hom).nonempty_presentation
    have hcl : IsClosedImmersion V.ι :=
      IsClosedImmersion.of_isPreimmersion V.ι (by rw [hrange]; exact isClosed_connectedComponent)
    have := P.isClosedImmersion
    exact ⟨⟨{ ambientDimension := P.ambientDimension
              immersion := V.ι ≫ P.immersion
              immersion_toBase := by simp [P.immersion_toBase] }⟩⟩
  let s : ConnectedComponents X.left → TopologicalSpace.Opens (ComplexPoint X) := fun c =>
    ⟨Point.overOpen (U c), Point.isOpen_overOpen (X := X) (U c)⟩
  have hdisjS : Pairwise (Function.onFun Disjoint s) := by
    intro a b hab
    rw [Function.onFun, disjoint_iff_inf_le]
    rintro z ⟨hza, hzb⟩
    exact (hab ((show ConnectedComponents.mk z.underlying = a from hza).symm.trans hzb)).elim
  have hcov : (⨆ c, s c) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨ConnectedComponents.mk z.underlying, rfl⟩
  let Hfun := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
    (ModuleCat.of ℚ ℚ)
  have hsFD : ∀ c, FiniteDimensional ℚ (Hfun.obj (TopCat.of (s c))) := by
    intro c
    obtain ⟨h1, h2, h3⟩ := hY c
    have h := hpiece _ h1 h2 h3
    let e : TopCat.of (ComplexPoint (ComplexPoint.openScheme X (U c))) ≅ TopCat.of (s c) :=
      TopCat.isoOfHomeo (ComplexPoint.openHomeomorph X (U c))
    exact Module.Finite.equiv (Hfun.mapIso e).toLinearEquiv
  have key : ∀ {ι : Type} [Finite ι] {F : ι → ModuleCat.{0} ℚ} (c : Limits.Cofan F),
      Limits.IsColimit c → (∀ i, FiniteDimensional ℚ (F i)) → FiniteDimensional ℚ c.pt := by
    intro ι _ F c hc hF
    let W : Submodule ℚ c.pt := ⨆ i, LinearMap.range (c.inj i).hom
    have hq : ModuleCat.ofHom W.mkQ = (0 : c.pt ⟶ ModuleCat.of ℚ (c.pt ⧸ W)) :=
      Limits.Cofan.IsColimit.hom_ext hc _ _ fun i => by
        ext x
        exact (Submodule.Quotient.mk_eq_zero W).2
          (Submodule.mem_iSup_of_mem i ⟨x, rfl⟩)
    have hW : W = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx := congrArg (fun f => f.hom x) hq
      exact (Submodule.Quotient.mk_eq_zero W).1 hx
    have hWFD : FiniteDimensional ℚ W := Submodule.finiteDimensional_iSup _
    exact Module.Finite.equiv (LinearEquiv.ofTop W hW)
  have hsup : FiniteDimensional ℚ (Hfun.obj (TopCat.of ↥(⨆ c, s c))) :=
    key _ (TauCeti.isColimitCofanSingularHomologyOpens s (ModuleCat.{0} ℚ)
      (ModuleCat.of ℚ ℚ) n hdisjS) hsFD
  let h : ↥(⨆ c, s c) ≃ₜ ComplexPoint X :=
    (Homeomorph.setCongr (by rw [hcov]; rfl)).trans (Homeomorph.Set.univ _)
  let e : TopCat.of ↥(⨆ c, s c) ≅ TopCat.of (ComplexPoint X) := TopCat.isoOfHomeo h
  exact Module.Finite.equiv (Hfun.mapIso e).toLinearEquiv

end HodgeAtoms

end
