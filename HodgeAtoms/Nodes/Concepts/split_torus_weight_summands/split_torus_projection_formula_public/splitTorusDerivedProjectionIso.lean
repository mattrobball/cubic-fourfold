module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusProjectionFormula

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











/-- The derived projection-formula isomorphism `Rp_* Lp^* K ≅ K ⊗^L_{𝒪_Y} 𝒪_Y[Λ]` for `K ∈ D_qc(Y)`. -/
def splitTorusDerivedProjectionIso {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (K : DerivedCategory.{u + 1} (DifferentialStackModules Y.X))
    (hK : IsDmSmallQcoh hY K) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let hTY := groupSchemeActionProduct_isDeligneMumford T Y hY
    let p : StackInGroupoids.Hom (groupSchemeActionProduct T.X Y).X Y.X :=
      groupSchemeActionProjectionPseudofunctor T.X Y
    let φp := inducedEtaleRingedToposMorphism p hY hTY
    (unboundedTotalDirectImage φp).obj ((dmStackDerivedPullback p hY hTY).obj K) ≅
      K ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules Y.X) 0).obj
        (groupAlgebraSheaf Y.X r) :=
  (splitTorusProjectionFormula r Y hY).derivedProjectionIso K hK

end HodgeAtoms
