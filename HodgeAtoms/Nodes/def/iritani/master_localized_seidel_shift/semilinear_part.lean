module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv
public import TauCeti.Algebra.Module.GradedModule.HomogeneousPart
import TauCeti.Algebra.DirectSum.Internal
import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift.homogeneous_parameter_translation_degree
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.homogeneity

public noncomputable section

namespace HodgeAtoms

local notation "L[" Y "]" => LocalizedBorelLoopCohomology Y ℂ

/-- Extracting a homogeneous component of a localized loop operator preserves
semilinearity for translation of the equivariant parameter. -/
theorem localizedBorelLoop_homogeneousPart_semilinear (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (b : ℤ) (K : L[Y] →ₗ[ℂ] L[Y])
    (hK : ∀ (c : HomogeneousParameterLocalization ℂ) (x : L[Y]),
      K (c • x) = homogeneousParameterTranslationAlgEquiv ℂ b c • K x) (r : ℤ) :
    let G : TauCeti.InternalGrading ℂ L[Y] ℤ :=
      ⟨localizedBorelLoopDegree Y ℂ, localizedBorelLoopDegree_isInternal Y ℂ⟩
    ∀ (c : HomogeneousParameterLocalization ℂ) (x : L[Y]),
      G.homogeneousPart G K r (c • x) =
        homogeneousParameterTranslationAlgEquiv ℂ b c • G.homogeneousPart G K r x := by
  classical
  intro G
  let _ : DirectSum.Decomposition G.piece := G.isInternal.chooseDecomposition
  let σ := homogeneousParameterTranslationAlgEquiv ℂ b
  have shift (c : HomogeneousParameterLocalization ℂ) (s : ℤ)
      (h : ∀ p x, x ∈ G.piece p → c • x ∈ G.piece (p + s))
      (h' : ∀ p x, x ∈ G.piece p → σ c • x ∈ G.piece (p + s)) (x : L[Y]) :
      G.homogeneousPart G K r (c • x) = σ c • G.homogeneousPart G K r x := by
    induction x using DirectSum.Decomposition.inductionOn G.piece with
    | zero => simp
    | @homogeneous p x =>
      rw [G.homogeneousPart_apply_of_mem G K r (h p x x.property), hK,
        G.homogeneousPart_apply_of_mem G K r x.property, add_right_comm p s r]
      exact (DirectSum.map_decompose_shift G.piece G.piece
        (DistribSMul.toAddMonoidHom L[Y] (σ c)) (· + s) (add_left_injective s)
        (fun p x hx => h' p x hx) (p + r) (K x)).symm
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  let S := Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n, p.IsHomogeneous n}
  have den (s : S) : ∃ n, s.val.IsHomogeneous n := by
    obtain ⟨s, hs⟩ := s
    induction hs using Submonoid.closure_induction with
    | mem x hx => exact hx.2
    | one => exact ⟨0, MvPolynomial.isHomogeneous_one Bool ℂ⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, ha.mul hb⟩
  intro c
  induction c using Localization.induction_on with
  | H q =>
    obtain ⟨f, s⟩ := q
    obtain ⟨ms, hs⟩ := den s
    change ∀ x : L[Y], G.homogeneousPart G K r (Localization.mk f s • x) =
      σ (Localization.mk f s) • G.homogeneousPart G K r x
    induction f using MvPolynomial.induction_on' with
    | add f g hf hg =>
      intro x
      rw [← Localization.add_mk_self, add_smul, map_add, hf, hg, map_add, add_smul]
    | monomial u a =>
      let f := MvPolynomial.monomial u a
      have hf : f.IsHomogeneous u.degree := MvPolynomial.isHomogeneous_monomial a rfl
      refine shift (Localization.mk f s) (2 * (u.degree : ℤ) - 2 * (ms : ℤ)) ?_ ?_
      · intro p x hx
        have h₁ := localizedBorelLoopDegree_mk_smul Y s ms hs p x hx
        have h₂ := localizedBorelLoopDegree_algebraMap_smul Y f u.degree hf _ _ h₁
        rw [← mul_smul, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
          mul_one, one_mul, show p - 2 * (ms : ℤ) + 2 * (u.degree : ℤ) =
            p + (2 * (u.degree : ℤ) - 2 * (ms : ℤ)) by omega] at h₂
        exact h₂
      · intro p x hx
        rw [← add_sub_assoc]
        exact homogeneousParameterTranslationAlgEquiv_smul_mem_degree Y b f u.degree hf
          s ms hs p x hx

end HodgeAtoms
