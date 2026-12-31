module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.ideal_analytification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.closed_subscheme_quotient_descent.homeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.closed_subscheme_quotient_descent.lrs_morphism
public import Hironaka.AnalyticSpace.Manifold.Defs
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic

/-!
# Descent of ambient evaluation to the quotient by an analytified ideal

For a coherent ideal `J` on `P = ℙᴺ_ℂ`, the Hironaka closed subspace `Q` of `P(ℂ)` cut out by
`J^an` is canonically homeomorphic to the complex points of `J.subscheme`, compatibly with the two
closed embeddings into `P(ℂ)`, and ambient regular evaluation descends to a unique morphism of
locally ringed spaces `h_J : Q → J.subscheme` lying over that homeomorphism, whose stalk maps are
the quotients `𝒪_{P,x}/J_x → 𝒪_{P^an,z}/J^an_z` of ambient evaluation and which preserves the
complex constants. No smoothness or reducedness of `J.subscheme` is assumed.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology Opposite
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The quotient of ambient regular evaluation by `J` and `J^an` descends to a unique morphism
of locally ringed spaces from Hironaka's closed subspace `P(ℂ)/J^an` to `J.subscheme`, over the
canonical homeomorphism with the complex points of `J.subscheme`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.closed_subscheme_quotient_descent"]
theorem closed_subscheme_quotient_descent (N : ℕ)
    (J : (ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))).IdealSheafData)
    (hJ : SheafOfModules.IsCoherent J.toModules) :
    let S₀ := Spec (CommRingCat.of ℂ)
    let Y : Over S₀ := Over.mk (ProjectiveSpace.toBase (Fin (N + 1)) S₀)
    letI : SmoothOfRelativeDimension N Y.hom := by
      simpa [Y, S₀] using projective_space_smooth_relative_dimension N
    letI : SecondCountableTopology (ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
    let M : AnalyticManifold ℂ (Fin N → ℂ) := ⟨ComplexPoint Y⟩
    let ambient : AnalyticSpace ℂ :=
      AnalyticSpace.toSpace (ContinuousLinearEquiv.refl ℂ (Fin N → ℂ)) M
    let O := Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)
    let Jan : Manifold.IdealSheaf O :=
      HodgeAtoms.«ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.ideal_analytification»
        N J hJ
    let Q : AnalyticSpace ℂ := AnalyticSpace.closedSubspace ambient Jan
    let ιQ : Q ⟶ ambient := AnalyticSpace.closedSubspaceι ambient Jan
    -- `J.subscheme` as a scheme over `Spec ℂ`, with its closed immersion over `Spec ℂ`
    let Z : Over S₀ := Over.mk (J.subschemeι ≫ Y.hom)
    let ιZ : Z ⟶ Y := Over.homMk J.subschemeι rfl
    let a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat :=
      TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩
    -- ambient regular evaluation (pinned down pointwise by its defining property)
    let φ : Y.left.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat a).obj O :=
      (pointwiseEvaluationSheafMorphism Y N ≫
        (TopCat.Sheaf.pushforward CommRingCat
          (TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩)).map
          (holomorphicStructureSheafHironakaIso (ComplexPoint Y)).hom :
        Y.left.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat
          (TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩)).obj
            (Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)))
    -- the complex constants of `J.subscheme`
    let cZ : ℂ →+* Γ(Z.left, ⊤) :=
      (Z.hom.appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
      ∃! e : Q.toLocallyRingedSpace.toTopCat ≃ₜ ComplexPoint Z,
      (∀ q, Point.map ιZ (e q) = ιQ.1.base q) ∧
      ∃! h : Q.toLocallyRingedSpace ⟶ Z.left.toLocallyRingedSpace,
        (∀ q, h.base q = Point.underlying (e q)) ∧
        (∀ (U : Y.left.Opens) (s : Γ(Y.left, U)) (q : Q.toLocallyRingedSpace.toTopCat)
            (hq : h.base q ∈ J.subschemeι ⁻¹ᵁ U) (hz : ιQ.1.base q ∈ (Opens.map a).obj U),
          h.stalkMap q (Z.left.presheaf.germ (J.subschemeι ⁻¹ᵁ U) (h.base q) hq
              (J.subschemeι.app U s)) =
            ιQ.1.stalkMap q (O.presheaf.germ ((Opens.map a).obj U) (ιQ.1.base q) hz
              (φ.hom.app (op U) s))) ∧
        (LocallyRingedSpace.Γ.map h.op).hom.comp cZ = Q.algebraMap := by
  -- Parent is the conjunction of the homeomorph and LRS-morphism children.
  -- Use the same sealed homeomorphism as the LRS child so the witness e matches by defeq.
  refine ExistsUnique.intro
    (closedSubschemeQuotientDescentHomeomorph N J hJ) ?hex ?huniq
  · refine And.intro ?hcomm ?hlrs
    · exact closedSubschemeQuotientDescentHomeomorph_comm N J hJ
    · exact closed_subscheme_quotient_descent_lrs_morphism N J hJ
  · intro e' he'
    exact closedSubschemeQuotientDescentHomeomorph_unique N J hJ e' he'.1

end HodgeAtoms

end
