module

public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforwardChild2
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforwardChild3
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforwardChild4
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.graded_module_induced_sheaf_morphism
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforwardChild5
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforwardChild6

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion

public section

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry HomogeneousLocalization

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- Let `R = ℂ[x₀,…,x₅]` with its total-degree grading, `F` a nonzero homogeneous
polynomial of degree 3, `A = R/(F)` with the quotient grading, and `q : R → A` the
quotient map. Let `P = Proj R`, `X = Proj A`, and `i : X → P` the closed immersion
induced by `q`, with comorphism `i♯ : 𝒪_P → i_* 𝒪_X`. For the ℤ-graded modules `R`
and `A`, write `R~` and `A~` for the associated quasi-coherent sheaves on `P`, and
`q~` for the sheaf map induced by `q`, which on `D₊(f)` sends `m / f^k` to `q(m) / f^k`.
There are isomorphisms of `𝒪_P`-modules `α : R~ → 𝒪_P` and `β : A~ → i_* 𝒪_X` with
`β ∘ q~ = i♯ ∘ α`. On each standard open `D₊(f)`, `f` homogeneous of positive degree,
`α` is the identity `R_(f) = 𝒪_P(D₊(f))`: a section is the degree-zero fraction
`m / f^k` if and only if `α` sends it to the canonical structure-sheaf section of that
same fraction. On each such `D₊(f)`, `i⁻¹(D₊(f)) = D₊(q(f))`, and `β` is the canonical
identification `A_(f) = A_(q(f)) = 𝒪_X(D₊(q(f))) = (i_* 𝒪_X)(D₊(f))`. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforward"]
theorem quotientSheafPushforward
    (F : R) (hF : F ≠ 0) (hhom : F ∈ 𝒜 3) :
    let A := R ⧸ Ideal.span {F}
    let q : R →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
    let ℬ := TauCeti.GradedAlgebra.quotientPiece 𝒜 (Ideal.span {F})
    let grading := quotientAlgebraIntegerGrading F hF hhom
    have hI : Ideal.IsHomogeneous 𝒜 (Ideal.span {F}) :=
      Ideal.homogeneous_span 𝒜 {F} (by rintro x rfl; exact ⟨3, hhom⟩)
    letI : GradedRing ℬ :=
      TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 (Ideal.span {F}) hI
    letI : DirectSum.Decomposition grading :=
      (quotientAlgebraIntegerGrading_isInternal F hF hhom).chooseDecomposition
    letI : SetLike.GradedSMul 𝒜ℤ grading :=
      quotientAlgebraIntegerGrading_gradedSMul F hF hhom
    let qlin : R →ₗ[R] A := Algebra.linearMap R A
    let hψ : LinearMap.IsHomogeneous qlin 𝒜ℤ grading 0 :=
      quotientAlgebraQuotientMap_isHomogeneous F hF hhom
    let Rtilde := associatedGradedModuleSheafOnProj 𝒜ℤ
    let Atilde := associatedGradedModuleSheafOnProj grading
    let qTilde := gradedModuleInducedSheafMorphism 𝒜ℤ grading qlin hψ
    let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left
    let i := cubicHypersurfaceInclusion F hF hhom
    let OP := SheafOfModules.unit (Proj 𝒜).ringCatSheaf
    let OX := SheafOfModules.unit X.ringCatSheaf
    let iPush := (Scheme.Modules.pushforward i).obj OX
    let iSharp := SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom
    ∃ (α : Rtilde ⟶ OP) (β : Atilde ⟶ iPush),
      IsIso α ∧ IsIso β ∧ qTilde ≫ β = α ≫ iSharp ∧
      ∀ (f : R) (d : ℕ) (hd : 0 < d) (hf : f ∈ 𝒜 d),
        let hqf : q f ∈ ℬ d := TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 (Ideal.span {F}) hf
        (∀ (k : ℕ) (m : R) (hm : m ∈ 𝒜 (k • d)),
          ∃ s : Rtilde.val.obj (op (Proj.basicOpen 𝒜 f)),
            (∀ y : Proj.basicOpen 𝒜 f,
              ∃ hden : f ^ k ∉ y.1.asHomogeneousIdeal,
                s.1 y = LocalizedModule.mk m ⟨f ^ k, hden⟩) ∧
            α.val.app (op (Proj.basicOpen 𝒜 f)) s =
              (Proj.basicOpenIsoAway 𝒜 f hf hd).hom
                (Away.mk 𝒜 hf k m hm)) ∧
        (∀ t : Rtilde.val.obj (op (Proj.basicOpen 𝒜 f)),
          ∃ (k : ℕ) (m : R) (hm : m ∈ 𝒜 (k • d)),
            (∀ y : Proj.basicOpen 𝒜 f,
              ∃ hden : f ^ k ∉ y.1.asHomogeneousIdeal,
                t.1 y = LocalizedModule.mk m ⟨f ^ k, hden⟩) ∧
            α.val.app (op (Proj.basicOpen 𝒜 f)) t =
              (Proj.basicOpenIsoAway 𝒜 f hf hd).hom
                (Away.mk 𝒜 hf k m hm)) ∧
        ∃ e : i ⁻¹ᵁ Proj.basicOpen 𝒜 f = Proj.basicOpen ℬ (q f),
          (∀ (k : ℕ) (a : A) (ha : a ∈ ℬ (k • d)),
            ∃ s : Atilde.val.obj (op (Proj.basicOpen 𝒜 f)),
              (∀ y : Proj.basicOpen 𝒜 f,
                ∃ hden : f ^ k ∉ y.1.asHomogeneousIdeal,
                  s.1 y = LocalizedModule.mk a ⟨f ^ k, hden⟩) ∧
              β.val.app (op (Proj.basicOpen 𝒜 f)) s =
                X.presheaf.map (eqToHom e).op
                  ((Proj.basicOpenIsoAway ℬ (q f) hqf hd).hom
                    (Away.mk ℬ hqf k a ha))) ∧
          (∀ t : Atilde.val.obj (op (Proj.basicOpen 𝒜 f)),
            ∃ (k : ℕ) (a : A) (ha : a ∈ ℬ (k • d)),
              (∀ y : Proj.basicOpen 𝒜 f,
                ∃ hden : f ^ k ∉ y.1.asHomogeneousIdeal,
                  t.1 y = LocalizedModule.mk a ⟨f ^ k, hden⟩) ∧
              β.val.app (op (Proj.basicOpen 𝒜 f)) t =
                X.presheaf.map (eqToHom e).op
                  ((Proj.basicOpenIsoAway ℬ (q f) hqf hd).hom
                    (Away.mk ℬ hqf k a ha))) := by
  dsimp only
  obtain ⟨α, hα, hαChart⟩ := quotientSheafPushforwardAlpha
  obtain ⟨β, hβ, hcomm, hβChart⟩ :=
    quotientSheafPushforwardBeta F hF hhom α hα hαChart
  refine ⟨α, β, hα, hβ, hcomm, ?_⟩
  intro f d hd hf
  exact ⟨(hαChart f d hd hf).1, (hαChart f d hd hf).2, hβChart f d hd hf⟩

end HodgeAtoms
