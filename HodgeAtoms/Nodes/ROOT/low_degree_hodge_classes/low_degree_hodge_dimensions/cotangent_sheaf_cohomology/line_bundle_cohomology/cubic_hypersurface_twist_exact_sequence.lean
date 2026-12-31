module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.DefiningSectionInducedTwistMultiplication
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.twist_multiplication_iso.mu11_isomorphism.standard_open_cover
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.line_bundle_cohomology.cubic_hypersurface_twist_exact_sequence.untwisted_sequence
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.line_bundle_cohomology.cubic_hypersurface_twist_exact_sequence.twist_square
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.line_bundle_cohomology.cubic_hypersurface_twist_exact_sequence.projection_unit_square
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For every integer twist of the projective space containing a cubic hypersurface,
the defining-section multiplication map and the canonical restriction map form a short
exact sequence. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.line_bundle_cohomology.cubic_hypersurface_twist_exact_sequence"]
theorem cubicHypersurfaceTwistExactSequence
    (F : R) (hF : F ≠ 0) (hhom : F ∈ 𝒜 3) (k : ℤ) :
    let P : Scheme := Proj 𝒜
    let X : Scheme := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left
    let i := HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
    let OPk : Scheme.Modules P := Proj.twistingSheaf 𝒜 k
    let OXk : X.Modules := (Scheme.Modules.pullback i).obj OPk
    ∃ hcomp :
      HodgeAtoms.definingSectionInducedTwistMultiplication ⟨F, hhom⟩ k ≫
        (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app OPk = 0,
      (ShortComplex.mk
        (HodgeAtoms.definingSectionInducedTwistMultiplication ⟨F, hhom⟩ k)
        ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app OPk) hcomp).ShortExact := by
  intro P X i OPk _
  let f := HodgeAtoms.definingSectionInducedTwistMultiplication ⟨F, hhom⟩ k
  let g := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app OPk
  -- the untwisted sequence `0 → 𝒪_P(-3) → 𝒪_P → i_* 𝒪_X → 0`
  let μ₀ : Proj.twistingSheaf 𝒜 (0 - 3) ⟶ SheafOfModules.unit P.ringCatSheaf :=
    HodgeAtoms.definingSectionInducedTwistMultiplication ⟨F, hhom⟩ 0 ≫
      (Proj.unitIsoTwistingSheafZero 𝒜).inv
  let iSharp : SheafOfModules.unit P.ringCatSheaf ⟶
      (Scheme.Modules.pushforward i).obj (SheafOfModules.unit X.ringCatSheaf) :=
    SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom
  have h1 : ∃ hcomp : μ₀ ≫ iSharp = 0, (ShortComplex.mk μ₀ iSharp hcomp).ShortExact :=
    cubicHypersurfaceUntwistedSequence F hF hhom
  have h2 : ∃ e₁ : OPk ⊗ Proj.twistingSheaf 𝒜 (0 - 3) ≅ Proj.twistingSheaf 𝒜 (k - 3),
      OPk ◁ μ₀ ≫ (ρ_ OPk).hom = e₁.hom ≫ f :=
    definingSectionInducedTwistMultiplication_tensor_square ⟨F, hhom⟩ k
  have :=
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top (fun j : Fin 6 => MvPolynomial.X j)
      (fun j => MvPolynomial.isHomogeneous_X ℂ j) proj_mvPolynomial_iSup_basicOpen_X_eq_top k
  have h3 : ∃ e₃ : OPk ⊗ (Scheme.Modules.pushforward i).obj (SheafOfModules.unit X.ringCatSheaf) ≅
      (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj OPk),
      OPk ◁ iSharp ≫ e₃.hom = (ρ_ OPk).hom ≫ g :=
    tensorPushforwardUnit_comorphism_square i OPk
  obtain ⟨hc₀, hex⟩ := h1
  obtain ⟨e₁, he₁⟩ := h2
  obtain ⟨e₃, he₃⟩ := h3
  have hT := Scheme.Modules.shortExact_map_tensorLeft OPk hex
  have hcomp : f ≫ g = 0 := by
    have : f = e₁.inv ≫ OPk ◁ μ₀ ≫ (ρ_ OPk).hom := by
      rw [he₁, Iso.inv_hom_id_assoc]
    have h0 : OPk ◁ μ₀ ≫ OPk ◁ iSharp = 0 :=
      ((ShortComplex.mk μ₀ iSharp hc₀).map (tensorLeft OPk)).zero
    rw [this, Category.assoc, Category.assoc, ← he₃, reassoc_of% h0, Limits.zero_comp,
      Limits.comp_zero]
  refine ⟨hcomp, ShortComplex.shortExact_of_iso ?_ hT⟩
  exact ShortComplex.isoMk e₁ (ρ_ OPk) e₃ he₁.symm he₃.symm

end HodgeAtoms
