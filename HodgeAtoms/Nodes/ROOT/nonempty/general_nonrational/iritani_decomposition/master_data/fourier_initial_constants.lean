module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_identification.normal_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.initial_scalars
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coproduct

@[expose] public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry (FiniteLocallyFreeSheaf)

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Zover[" X "," I "]" =>
  (Over.mk (Scheme.IdealSheafData.subschemeι I ≫ Over.hom X) : Over S)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

/-- Assemble Iritani's Fourier initial constants `(λ_j, q_j, h_j)` for a smooth closed
subvariety `Z ⊂ X` of codimension `r ≥ 2`: `λ_j` and `q_j` lie in the complex Laurent graded
completion `L = ℂ[z]((a))` (with `a = 𝔮^(-1/𝔰)`), and `h_j` scales the complex
singular-cohomology image `ρ = c₁(N_{Z/X}) ∈ H²(Z(ℂ); ℂ)` of the rank-`r` normal bundle. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants"]
noncomputable def fourierInitialConstants
    (X : Over S) [Smooth X.hom] [IsProjective X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    (d r j : ℕ) (hr : 2 ≤ r)
    (hXdim : TauCeti.IsPureDimensional (d + r) X.left)
    (hZdim : TauCeti.IsPureDimensional d I.subscheme)
    [SmoothOfRelativeDimension d (Zover[X,I]).hom]
    [T2Space (ComplexPoint Zover[X,I])]
    [SecondCountableTopology (ComplexPoint Zover[X,I])] :
    (HodgeAtoms.BlowupCoefficientRings.laurentGradedCompletion ℂ 2 (by norm_num)
      (if Even (r : ℤ) then -2 else -1)
      (by split_ifs <;> norm_num)).1 ×
      (HodgeAtoms.BlowupCoefficientRings.laurentGradedCompletion ℂ 2 (by norm_num)
        (if Even (r : ℤ) then -2 else -1)
        (by split_ifs <;> norm_num)).1 ×
      Hℂ (TopCat.of (ComplexPoint Zover[X,I])) 2 := by
  let completion := HodgeAtoms.BlowupCoefficientRings.laurentGradedCompletion ℂ 2
    (by norm_num) (if Even (r : ℤ) then -2 else -1) (by split_ifs <;> norm_num)
  let scalars := fourierInitialScalars r j hr completion
  letI : Smooth (I.subschemeι ≫ X.hom) :=
    SmoothOfRelativeDimension.smooth d (Zover[X,I]).hom
  let N₀ := SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj
  have hN : ∃ h : Scheme.Modules.isFiniteLocallyFree I.subscheme N₀,
      FiniteLocallyFreeSheaf.isConstantRank I.subscheme r ⟨N₀, h⟩ := by
    obtain ⟨_, _, _, _, h, q, hq, hqRank, _⟩ :=
      HodgeAtoms.normal_rank X.left I.subscheme I.subschemeι d r X.hom (I.subschemeι ≫ X.hom)
        rfl hr hXdim hZdim
    refine ⟨h, (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).2 ?_⟩
    intro z
    obtain ⟨k, hk⟩ := ((Opens.coversTop_iff _ _).1 q.coversTop).exists_mem z
    let := hq.isIso k
    rw [FiniteLocallyFreeSheaf.rank_apply_eq_natCard _ hk (q.generators k),
      Nat.card_congr (hqRank k).some]
    simp
  let N : FiniteLocallyFreeSheaf.FixedRank I.subscheme r := ⟨⟨N₀, hN.choose⟩, hN.choose_spec⟩
  let ρ : Hℂ (TopCat.of (ComplexPoint Zover[X,I])) 2 :=
    HodgeAtoms.complexIntegralClass (TopCat.of (ComplexPoint Zover[X,I])) 2
      (HodgeAtoms.algebraicVectorBundleFirstChernClass Zover[X,I] d r N)
  exact (scalars.1, scalars.2, hScalar r j • ρ)

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
