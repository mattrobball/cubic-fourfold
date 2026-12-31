module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.child1
public import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.child2
import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.child3.integer_inclusion_mono
import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.child3.exponential_epi
import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.child3.exponential_exact
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Adjunction.Additive

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- For a smooth real manifold `M`, the composite of the canonical integer inclusion
`smoothIntegerInclusion d M : ℤ_M ⟶ A_M` and the smooth exponential morphism
`smoothExponential d M : A_M ⟶ A_M^*` is zero, and the resulting smooth exponential short complex
`0 → ℤ_M → A_M → A_M^* → 0` is short exact in the category of sheaves of abelian groups on `M`. -/
@[blueprint "def.concept.smooth_exponential_sequence_and_transition_class.child3"]
theorem smoothExponentialSequence_shortExact
    (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin d → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M] :
    ∃ (hzero : smoothIntegerInclusion d M ≫ smoothExponential d M = 0),
      (ShortComplex.mk (smoothIntegerInclusion d M) (smoothExponential d M) hzero).ShortExact := by
  refine ⟨?_, ?_⟩
  · let J := Opens.grothendieckTopology (TopCat.of M)
    let A := smoothSheafAddCommGroup (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ
    let F := (CategoryTheory.Sheaf.additiveUnitsFunctor J).obj
      (smoothSheafCommRing (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ)
    let hT : Limits.IsTerminal (⊤_ (Opens (TopCat.of M))) := Limits.terminalIsTerminal
    let adj := constantSheafAdj J AddCommGrpCat hT
    let φ : AddCommGrpCat.of ℤ ⟶ A.obj.obj (op (⊤_ (Opens (TopCat.of M)))) :=
      AddCommGrpCat.ofHom
        { toFun := fun k => Additive.ofMul (ContMDiffMap.const (k : ℂ))
          map_zero' := ContMDiffMap.ext fun _ => by
            change ((0 : ℤ) : ℂ) = 0
            exact Int.cast_zero
          map_add' := fun a b => ContMDiffMap.ext fun _ => by
            change ((a + b : ℤ) : ℂ) = (a : ℂ) + (b : ℂ)
            exact Int.cast_add a b }
    have h1 := adj.homEquiv_naturality_right_symm (X := AddCommGrpCat.of ℤ)
      (Y := A) (Y' := F) φ (smoothExponential d M)
    have h2 : φ ≫ ((sheafSections J AddCommGrpCat).obj (op (⊤_ (Opens (TopCat.of M))))).map
        (smoothExponential d M) = 0 := by
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro n
      refine Units.ext (ContMDiffMap.ext fun x => ?_)
      change Complex.exp (2 * Real.pi * Complex.I * (n : ℂ)) = 1
      rw [mul_comm, Complex.exp_int_mul_two_pi_mul_I]
    refine Eq.trans h1.symm ?_
    rw [h2]
    exact map_zero (adj.homAddEquiv (AddCommGrpCat.of ℤ) F).symm
  · exact ShortComplex.ShortExact.mk' (smoothExponential_exact d M _)
      (smoothIntegerInclusion_mono d M) (smoothExponential_epi d M)

end HodgeAtoms
