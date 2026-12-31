module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.child2
public import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.Topology.Sheaves.LocallySurjective
import Oka.Algebra.Category.Grp.Sheaf.LocallySurjective
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.holomorphic_smooth_exponential_boundary_naturality.inclusion_morphism_of_exponential_sequences.smooth_local_logarithm
import HodgeAtoms.Nodes.«def».concept.smooth_exponential_sequence_and_transition_class.child2.api.smoothExponential_apply

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open scoped ContDiff Manifold
namespace HodgeAtoms

/-- The smooth exponential morphism is an epimorphism of sheaves. -/
@[blueprint "def.concept.smooth_exponential_sequence_and_transition_class.child3.exponential_epi"]
lemma smoothExponential_epi (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin d → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M] :
    Epi (smoothExponential d M) := by
  have h_local : CategoryTheory.Sheaf.IsLocallySurjective (smoothExponential d M) := by
    change TopCat.Presheaf.IsLocallySurjective (smoothExponential d M).hom
    rw [TopCat.Presheaf.isLocallySurjective_iff]
    intro U s x hx
    let u := Additive.toMul s
    let g : M → ℂ := Function.extend Subtype.val u.val.val 0
    have hg : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) ∞ g U :=
      ContMDiffMap.contMDiffOn_extend U u.val 0
    have hne : ∀ y ∈ (U : Set M), g y ≠ 0 := by
      intro y hy
      let yU : U := ⟨y, hy⟩
      have heval : g y = u.val.val yU := by
        change Function.extend Subtype.val u.val.val 0 (Subtype.val yU) = _
        exact Subtype.val_injective.extend_apply u.val.val 0 yU
      rw [heval]
      let ev : C^∞⟮𝓘(ℝ, Fin d → ℝ), U; 𝓘(ℝ, ℂ), ℂ⟯ →+* ℂ :=
        ContMDiffMap.evalRingHom yU
      have hmul : ev u.val * ev u.inv = 1 := congrArg ev u.val_inv
      have hval : ev u.val ≠ 0 := by
        intro hzero
        simp [hzero] at hmul
      change u.val.val yU ≠ 0 at hval
      exact hval
    obtain ⟨V, f, hVopen, hxV, hVU, hf, hexp⟩ :=
      smooth_local_logarithm U.isOpen hg hne hx
    let V' : Opens (TopCat.of M) := ⟨V, hVopen⟩
    let fV : C^∞⟮𝓘(ℝ, Fin d → ℝ), V'; 𝓘(ℝ, ℂ), ℂ⟯ :=
      ⟨fun z => f z, fun z => by
        apply (contMDiffAt_subtype_iff (x := z)).2
        exact (hf z.val z.property).contMDiffAt (hVopen.mem_nhds z.property)⟩
    have hVle : V' ≤ U := by
      intro y hy
      exact hVU hy
    refine ⟨V', hVle, ?_⟩
    constructor
    · refine ⟨Additive.ofMul fV, ?_⟩
      apply Additive.toMul.injective
      apply Units.ext
      apply ContMDiffMap.ext
      intro z
      change
        (Additive.toMul ((smoothExponential d M).hom.app (op V') (Additive.ofMul fV))).val.val z =
          (Additive.toMul (TopCat.Presheaf.restrictOpen s V' hVle)).val.val z
      have hformula := HodgeAtoms.smoothExponential_apply
        d M V' (Additive.ofMul fV) z
      rw [hformula]
      change Complex.exp ((2 * ↑Real.pi * Complex.I) * fV z) =
        (Additive.toMul ((((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of M))).obj
            (smoothSheafCommRing (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ)).obj.map
              (homOfLE hVle).op) s)).val.val z
      have hres := CategoryTheory.Sheaf.additiveUnitsFunctor_obj_map_apply
        (Opens.grothendieckTopology (TopCat.of M))
        (smoothSheafCommRing (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ)
        (homOfLE hVle).op s
      change
        (ConcreteCategory.hom
          (((CategoryTheory.Sheaf.additiveUnitsFunctor
            (Opens.grothendieckTopology (TopCat.of M))).obj
              (smoothSheafCommRing (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ)).obj.map
                (homOfLE hVle).op)) s = _ at hres
      rw [hres]
      change Complex.exp ((2 * ↑Real.pi * Complex.I) * fV z) =
        (Units.map
          ((smoothSheafCommRing (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ).obj.map
            (homOfLE hVle).op).hom.toMonoidHom (Additive.toMul s)).val.val z
      rw [Units.coe_map]
      have hevalz : g z.val = u.val.val ⟨z.val, hVU z.property⟩ := by
        change Function.extend Subtype.val u.val.val 0 z.val = _
        exact Subtype.val_injective.extend_apply u.val.val 0 ⟨z.val, hVU z.property⟩
      change Complex.exp ((2 * ↑Real.pi * Complex.I) * f z.val) =
        u.val.val ⟨z.val, hVU z.property⟩
      rw [hexp z.val z.property, hevalz]
    · exact hxV
  exact (CategoryTheory.Sheaf.isLocallySurjective_iff_epi_addCommGrp
    (smoothExponential d M)).mp h_local

end HodgeAtoms
