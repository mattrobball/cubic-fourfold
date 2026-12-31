module
public meta import HodgeAtoms.Blueprint.Attr
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.Topology.KrullDimension.ClosedCover
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.FunctorOfPoints
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading.scheme_normal_cone_pure_dimension
import HodgeAtoms.Nodes.def.chow.bundle_space_rep_bridge
import HodgeAtoms.Nodes.def.stack_layer.pure_rel_dim_cancel
public import TauCeti.AlgebraicGeometry.NormalCone.Regular.NormalBundle
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.BlowupDimension
public import Mathlib.Basic.Complex.Basic
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
/-- The centre of a regular immersion into a smooth scheme of pure dimension
has pure dimension obtained by subtracting the rank of its normal bundle. -/
@[blueprint "HodgeAtoms.Stack.regularCentre_pureDimension"]
theorem regularCentre_pureDimension {X Z : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of ℂ))
    [LocallyOfFiniteType s] {n r : ℕ} [hsn : SmoothOfRelativeDimension n s]
    (i : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion i] (hi : i.IsRegularImmersion r) :
    PureRelativeDimension (n-r) (i ≫ s) ∧
    Stacks.AlgebraicGeometry.RelativeDimension (i ≫ s) (n-r) ∧
    (Nonempty Z → r ≤ n) := by
  obtain ⟨hs, hp⟩ := (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp
    hsn
  have hc := schemeNormalCone_pureDimension s i n ((pureRelativeDimension_iff_of_field s).mp hp).2
  let E := hi.normalBundle.obj
  let V := ((totalSpaceScheme Z).obj E).left
  let p : V ⟶ Z := ((totalSpaceScheme Z).obj E).hom
  have hv : TauCeti.IsPureDimensional n V :=
    hc.homeomorph (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso
      (asIso hi.normalConeOverIsoTotalSpaceScheme.hom.left)))
  have hsm : SmoothOfRelativeDimension r p :=
    totalSpaceScheme_smoothOfRelativeDimension E hi.normalBundle.rank_apply
  obtain ⟨hps, hpr⟩ := (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hsm
  let z : Over.mk (𝟙 Z) ⟶ (MorphismProperty.Over.forget _ _ Z).obj
      ((totalSpaceScheme Z).obj E) := (totalSpaceHomEquiv E (Over.mk (𝟙 Z))).symm 0
  let f : Z ⟶ V := z.left
  have hsurj : Surjective p := by
    have hz : f ≫ p = 𝟙 Z := Over.w z
    refine ⟨fun x => ⟨f x, ?_⟩⟩
    change p (f x) = x
    rw [← Scheme.Hom.comp_apply, hz]
    rfl
  have hcomp : PureRelativeDimension n (p ≫ i ≫ s) := by
    rw [pureRelativeDimension_iff_of_field]
    refine ⟨?_, hv⟩
    rw [relativeDimensionLE_iff_of_field, TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents V]
    refine iSup_le fun C => ?_
    rw [TauCeti.isPureDimensional_iff.mp hv C.val C.property]
  have h := pureRelativeDimension_of_flat_surjective_comp p (i ≫ s) r n
  refine ⟨h, ?_, fun hZ => ?_⟩
  · apply (Stacks.WeilCohomology.relativeDimension_iff_forall_topologicalKrullDimAt_of_field (i ≫ s) _).2
    intro x
    let : Z.Over (Spec (CommRingCat.of ℂ)) := ⟨i ≫ s⟩
    have : LocallyOfFiniteType (Z ↘ Spec (CommRingCat.of ℂ)) := inferInstanceAs (LocallyOfFiniteType (i ≫ s))
    have hx := topologicalKrullDimAt_eq_of_isPureDimensional (k := ℂ) (X := Z)
      ((pureRelativeDimension_iff_of_field (i ≫ s)).mp h).2 x
    rw [TauCeti.topologicalKrullDimAt_eq_iInf] at hx
    refine Eq.trans ?_ hx
    let e : {U : Set Z // x ∈ U ∧ IsOpen U} ≃ {U : Set Z // IsOpen U ∧ x ∈ U} :=
      ⟨fun U => ⟨U.val, U.property.symm⟩, fun U => ⟨U.val, U.property.symm⟩,
        fun _ => rfl, fun _ => rfl⟩
    exact Equiv.iInf_congr e (fun _ => rfl)
  · have : Nonempty V := ⟨f hZ.some⟩
    exact le_of_pureRelativeDimension_flat_surjective_comp p (i ≫ s) r n
end HodgeAtoms.Stack
