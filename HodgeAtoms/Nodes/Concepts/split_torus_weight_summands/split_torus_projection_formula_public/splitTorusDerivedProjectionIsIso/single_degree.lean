module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsMonomialNormalized
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.degree_zero
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.derived_unit_shift
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.projection_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.canonical_projection_morphism

/-!
# The projection formula along the split torus for a quasi-coherent module in any degree
-/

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

/-- If the derived projection morphism at the unit is an isomorphism at a module placed in degree
zero, then it is one at the module placed in any degree. -/
private theorem isIso_projection_single_of_zero {X Z : StackInGroupoids.{u}}
    (φ : Sheaf.RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Z.toSchPseudofunctor))
    (M : DifferentialStackModules X) (n : ℤ)
    (h0 : IsIso ((Sheaf.canonicalProjectionMorphism (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Z.toSchPseudofunctor) φ).1
      (𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules Z)))
      ((DerivedCategory.singleFunctor (DifferentialStackModules X) 0).obj M))) :
    IsIso ((Sheaf.canonicalProjectionMorphism (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Z.toSchPseudofunctor) φ).1
      (𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules Z)))
      ((DerivedCategory.singleFunctor (DifferentialStackModules X) n).obj M)) := by
  let : (Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Z.toSchPseudofunctor) φ).Braided :=
    Sheaf.pullback_symmetric_monoidal (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Z.toSchPseudofunctor) φ
  rw [(Sheaf.canonicalProjectionMorphism (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing Z.toSchPseudofunctor) φ).2.1] at h0 ⊢
  obtain ⟨U, U', ⟨e⟩, ⟨e'⟩, ⟨i⟩⟩ :=
    exists_invertible_single_iso (structureSheafCommRing X.toSchPseudofunctor) M n
  exact isIso_projection_tensor_of_invertible
    (Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Z.toSchPseudofunctor) φ)
    (Sheaf.derivedPullbackDirectImageAdjunction (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Z.toSchPseudofunctor) φ).derivedAdj
    (𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules Z))) e e' i h0

/-- Let `T` be the split torus of rank `r` over `S`, `Y` a Deligne–Mumford stack over `S` and
`p : T ×_S Y ⟶ Y` the projection. The canonical derived projection morphism of `p` at the tensor
unit is an isomorphism at every quasi-coherent module placed in any degree. -/
theorem splitTorusDerivedProjection_isIso_single {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let P := (groupSchemeActionProduct T.X Y).X
    let hP := groupSchemeActionProduct_isDeligneMumford T Y hY
    let p : StackInGroupoids.Hom P Y.X := groupSchemeActionProjectionPseudofunctor T.X Y
    let φ := inducedEtaleRingedToposMorphism p hY hP
    let RM := structureSheafCommRing Y.X.toSchPseudofunctor
    let RU := structureSheafCommRing P.toSchPseudofunctor
    ∀ (M : DifferentialStackModules Y.X), M.IsQuasicoherent → ∀ n : ℤ,
      IsIso ((Sheaf.canonicalProjectionMorphism RM RU φ).1
        (𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules P)))
        ((DerivedCategory.singleFunctor (DifferentialStackModules Y.X) n).obj M)) :=
  fun M hM n => isIso_projection_single_of_zero _ M n
    (splitTorusDerivedProjection_isIso_single_zero r Y hY M hM)

end HodgeAtoms
