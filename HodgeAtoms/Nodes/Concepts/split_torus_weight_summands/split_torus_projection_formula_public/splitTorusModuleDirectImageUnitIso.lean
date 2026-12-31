module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsMonomialNormalized
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusAffineEvaluation
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusFreeIsoOfCharts

public noncomputable section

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

/-- The ordinary direct image of the structure sheaf along the split torus projection
`p : 𝔾_{m,S}^r ×_S Y ⟶ Y` is isomorphic to the group algebra sheaf `𝒪_Y[ℤ^r]`. -/
@[blueprint "split_torus_module_direct_image_unit_iso"]
theorem splitTorusModuleDirectImageUnitIso {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let P := (groupSchemeActionProduct T.X Y).X
    let hP := groupSchemeActionProduct_isDeligneMumford T Y hY
    let p : StackInGroupoids.Hom P Y.X := groupSchemeActionProjectionPseudofunctor T.X Y
    let φ := inducedEtaleRingedToposMorphism p hY hP
    Nonempty ((Sheaf.moduleDirectImage φ).obj
      (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor))) ≅
        groupAlgebraSheaf Y.X r) := by
  intro T P hP p φ
  obtain ⟨σ, hσ⟩ := splitTorusAffineEvaluation r Y hY
  haveI := splitTorusFreeIsoOfCharts r Y _ σ hσ
  exact ⟨(asIso (SheafOfModules.freeHomEquiv _ |>.symm σ)).symm⟩

end HodgeAtoms
