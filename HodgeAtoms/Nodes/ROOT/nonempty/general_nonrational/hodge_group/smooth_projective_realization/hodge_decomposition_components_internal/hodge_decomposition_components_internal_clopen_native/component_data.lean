module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change.ulift_comparison

public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Manifold.DeRham.Kahler.Decomposition
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth

public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization

/-- A smooth projective complex scheme has finitely many connected components, each the image of
an integral smooth projective clopen immersion, enumerated without repetition. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_decomposition_components_internal.hodge_decomposition_components_internal_clopen_native.component_data"]
theorem componentData_exists
    (X : Over (Spec (CommRingCat.of ℂ))) [Smooth X.hom] [IsProjective X.hom] :
    ∃ (r : ℕ) (Y : Fin r → Over (Spec (CommRingCat.of ℂ))) (i : ∀ a, Y a ⟶ X)
      (_ : ∀ a, AlgebraicGeometry.IsIntegral (Y a).left) (_ : ∀ a, Smooth (Y a).hom)
      (_ : ∀ a, IsProjective (Y a).hom),
      (∀ a, IsOpenImmersion (i a).left ∧ IsClosedImmersion (i a).left) ∧
      (∀ a, ∃ x : X.left, Set.range (i a).left.base = connectedComponent x) ∧
      (∀ x : X.left, ∃ a, Set.range (i a).left.base = connectedComponent x) ∧
      (∀ a b : Fin r, a ≠ b → Set.range (i a).left.base ≠ Set.range (i b).left.base) := by
  classical
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : AlgebraicGeometry.IsNoetherian X.left := ⟨⟩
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
  have : DiscreteTopology (ConnectedComponents X.left) :=
    ConnectedComponents.discreteTopology_iff.mpr hopen
  have : Finite (ConnectedComponents X.left) := finite_of_compact_of_discrete
  let U : ConnectedComponents X.left → X.left.Opens := fun c =>
    ⟨ConnectedComponents.mk ⁻¹' {c},
      (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩
  have hUset : ∀ x : X.left,
      (U (ConnectedComponents.mk x) : Set X.left) = connectedComponent x :=
    fun x => connectedComponents_preimage_singleton
  have hY : ∀ c,
      AlgebraicGeometry.IsIntegral (ComplexPoint.openScheme X (U c)).left ∧
      Smooth (ComplexPoint.openScheme X (U c)).hom ∧
      IsProjective (ComplexPoint.openScheme X (U c)).hom ∧
      IsOpenImmersion (ComplexPoint.openInclusion X (U c)).left ∧
      IsClosedImmersion (ComplexPoint.openInclusion X (U c)).left ∧
      ∃ x : X.left, Set.range (ComplexPoint.openInclusion X (U c)).left.base =
        connectedComponent x ∧ ConnectedComponents.mk x = c := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    have hVset := hUset x
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ ∃ y : X.left, _ ∧ _
    generalize hV : U (ConnectedComponents.mk x) = V at hVset ⊢
    have hrange : Set.range V.ι = connectedComponent x := by
      rw [Scheme.Opens.range_ι, hVset]
    have hS : Smooth (V.ι ≫ X.hom) := inferInstance
    have hne : Nonempty V.toScheme :=
      ⟨⟨x, by rw [← SetLike.mem_coe, hVset]; exact mem_connectedComponent⟩⟩
    have : ConnectedSpace V.toScheme := by
      have hpre : _root_.IsPreconnected (Set.univ : Set V.toScheme) := by
        have := isPreconnected_connectedComponent (x := x)
        rw [← hrange, ← Set.image_univ] at this
        exact V.isOpenEmbedding.isInducing.isPreconnected_image.mp this
      exact { isPreconnected_univ := hpre, toNonempty := hne }
    have : IrreducibleSpace V.toScheme :=
      irreducibleSpace_of_smooth_connectedSpace (K := ℂ) (X := V.toScheme) (V.ι ≫ X.hom)
    have : AlgebraicGeometry.IsReduced V.toScheme := isReduced_of_smooth (V.ι ≫ X.hom)
    have hint : AlgebraicGeometry.IsIntegral V.toScheme :=
      isIntegral_of_irreducibleSpace_of_isReduced _
    have hcl : IsClosedImmersion V.ι :=
      IsClosedImmersion.of_isPreimmersion V.ι (by rw [hrange]; exact isClosed_connectedComponent)
    obtain ⟨P⟩ := (inferInstance : IsProjective X.hom).nonempty_presentation
    have := P.isClosedImmersion
    refine ⟨hint, hS, ?_, (inferInstance : IsOpenImmersion V.ι), hcl, x, hrange, rfl⟩
    exact ⟨⟨{ ambientDimension := P.ambientDimension
              immersion := V.ι ≫ P.immersion
              immersion_toBase := by simp [P.immersion_toBase] }⟩⟩
  let e : Fin (Nat.card (ConnectedComponents X.left)) ≃ ConnectedComponents X.left :=
    (Finite.equivFin _).symm
  refine ⟨_, fun a => ComplexPoint.openScheme X (U (e a)),
    fun a => ComplexPoint.openInclusion X (U (e a)), fun a => (hY (e a)).1,
    fun a => (hY (e a)).2.1, fun a => (hY (e a)).2.2.1,
    fun a => ⟨(hY (e a)).2.2.2.1, (hY (e a)).2.2.2.2.1⟩, fun a => ?_, fun x => ?_,
    fun a b hab h => ?_⟩
  · obtain ⟨x, hx, -⟩ := (hY (e a)).2.2.2.2.2
    exact ⟨x, hx⟩
  · refine ⟨e.symm (ConnectedComponents.mk x), ?_⟩
    obtain ⟨y, hy, hyc⟩ := (hY (e (e.symm (ConnectedComponents.mk x)))).2.2.2.2.2
    rw [e.apply_symm_apply] at hyc
    exact hy.trans (ConnectedComponents.coe_eq_coe.mp hyc)
  · obtain ⟨x, hx, hxc⟩ := (hY (e a)).2.2.2.2.2
    obtain ⟨y, hy, hyc⟩ := (hY (e b)).2.2.2.2.2
    exact hab (e.injective (hxc.symm.trans ((ConnectedComponents.coe_eq_coe.mpr
      (hx.symm.trans (h.trans hy))).trans hyc)))

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization
