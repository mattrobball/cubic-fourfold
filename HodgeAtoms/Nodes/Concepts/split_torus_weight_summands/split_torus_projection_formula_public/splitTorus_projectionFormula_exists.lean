module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsMonomialNormalized
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsMonomialNormalized.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusModuleDirectImageUnitIso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedDirectImageUnitIso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusModuleProjectionIso

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512




set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor









set_option backward.isDefEq.respectTransparency true in
/-- For the split torus `T = 𝔾_{m,S}^r` over any scheme `S` and any Deligne–Mumford stack `Y`
over `S`, pushing forward along `p : T ×_S Y ⟶ Y` identifies `Rp_* 𝒪_{T ×_S Y}` with `𝒪_Y[Λ]`
and satisfies the derived and underived projection formulas `Rp_* Lp^* K ≅ 𝒪_Y[Λ] ⊗^L K` and
`p_* p^* H ≅ 𝒪_Y[Λ] ⊗ H`. -/
@[blueprint "split_torus_projection_formula"]
theorem splitTorus_projectionFormula_exists {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X) :
    ∃ pf : SplitTorusProjectionFormulaData r Y hY, SplitTorusProjectionFormulaData.IsMonomialNormalized pf := by
  obtain ⟨eM⟩ := splitTorusModuleDirectImageUnitIso r Y hY
  obtain ⟨eD, hDeq⟩ := splitTorusDerivedDirectImageUnitIso r Y hY
  obtain ⟨eP, hPnat, hPmono⟩ := splitTorusModuleProjectionIso r Y hY
  refine ⟨{ moduleDirectImageUnitIso := eM
            derivedDirectImageUnitIso := eD
            derivedProjection_isIso := splitTorusDerivedProjectionIsIso r Y hY
            moduleProjectionIso := eP
            moduleProjectionIso_natural := by
              intro φ H₁ H₂ h₁ h₂ f
              convert hPnat h₁ h₂ f using 1 }, (isMonomialNormalized_iff _).2 ⟨?_, ?_⟩⟩
  · exact (derivedUnitMatchesMonomials_iff _).2 hDeq
  · exact (moduleFormulaMatchesMonomials_iff _).2 hPmono



end HodgeAtoms
