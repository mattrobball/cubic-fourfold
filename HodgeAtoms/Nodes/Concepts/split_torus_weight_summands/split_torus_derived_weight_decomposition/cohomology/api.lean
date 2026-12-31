module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.homology_action
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.projector_comp
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.orthogonal_unitLaw
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.orthogonal_cocycleLaw
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api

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

/-- Cohomology carries the induced torus linearization, and its weight
projectors are the images of the derived projectors. -/
theorem derivedWeight_cohomology {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    {K : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)}
    (desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) K
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin r))).X
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S)
        (G := (splitTorusOver S (ULift.{u} (Fin r))).X)
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase))) :
    DerivedWeightCohomologyCompat r Y hY K desc := by
  classical
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let Z₀ := StackOver.ofSlice Y.val Y.property.1 Y.property.2
  let Z : StackOver S := ⟨Z₀.X, Z₀.toBase⟩
  let hP := groupSchemeActionProduct_isDeligneMumford T Z hY
  let hD := groupSchemeActionTriple_isDeligneMumford T Z hY
  let act := trivialDmStackGroupAction T Y
  let H (n : ℤ) := DerivedCategory.homologyFunctor (DifferentialStackModules Z.X) n
  let e (n : ℤ) (i : TauCeti.SplitTorus.characterGroup (Fin r)) :=
    (H n).map (derivedWeightProjector r Y hY K desc i)
  have ho (n : ℤ) (i k : TauCeti.SplitTorus.characterGroup (Fin r)) :
      e n i ≫ e n k = if i = k then e n i else 0 := by
    unfold e
    rw [← (H n).map_comp, derivedWeightProjector_comp r Y hY desc i k]
    by_cases h : i = k
    · subst i
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, Functor.map_zero]
  choose hH l hl using fun n => exists_homology_torus_action r Y hY n desc
  have unit (n : ℤ) := splitTorus_unitLaw_of_orthogonal r Y hY ((H n).obj K)
    (hH n) (e n) (ho n) (l n) (hl n).2
  have cocycle (n : ℤ) := splitTorus_cocycleLaw_of_orthogonal r Y hY ((H n).obj K)
    (hH n) (e n) (ho n) (l n) (hl n).2
  let lin (n : ℤ) : DmStackModuleLinearization S T.X hY act hP hD ((H n).obj K) :=
    ⟨l n, unit n, cocycle n⟩
  refine ⟨hH, lin, fun n => (hl n).1, ?_⟩
  intro n i
  rw [moduleWeightProjector_def r Y hY _ (hH n) (lin n) i]
  exact (hl n).2 i

end HodgeAtoms
