module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_rhom_plus_bounded
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.NormalChartTransitivityData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.conormalTruncation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion_dual_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import StacksFrontier.AlgebraicGeometry.Duality.KoszulGeneration.TruncationCriterion

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
import StacksFrontier.AlgebraicGeometry.Perfect.RelativeExtCanonical.HocolimUnit
import StacksFrontier.Deformation.RingThickening.CotangentObstructionBaseChange

public section

open CategoryTheory Limits Pretriangulated Opposite MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- Detect an isomorphism after upper truncation by testing maps out of
objects in the corresponding aisle. -/
theorem isIso_truncLE_of_postcomp {D : Type*} [Category* D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ i : ℤ, (shiftFunctor D i).Additive]
    [Pretriangulated D] (t : Triangulated.TStructure D) {X Y : D} (f : X ⟶ Y) (n : ℤ)
    (h : ∀ Z : D, t.IsLE Z n → Function.Bijective (fun g : Z ⟶ X => g ≫ f)) :
    IsIso ((t.truncLE n).map f) := by
  let ι := t.truncLEι n
  let F := t.truncLE n
  have sq : F.map f ≫ ι.app Y = ι.app X ≫ f := ι.naturality f
  obtain ⟨g, hg⟩ := (h (F.obj Y) inferInstance).2 (ι.app Y)
  change g ≫ f = ι.app Y at hg
  let k := t.liftTruncLE g n
  have hk : k ≫ ι.app X = g := t.liftTruncLE_ι g n
  refine ⟨k, t.to_truncLE_obj_ext ?_, t.to_truncLE_obj_ext ?_⟩
  · apply (h (F.obj X) inferInstance).1
    change ((F.map f ≫ k) ≫ ι.app X) ≫ f = (𝟙 _ ≫ ι.app X) ≫ f
    rw [Category.assoc (F.map f) k, hk, Category.assoc, hg, sq, Category.id_comp]
  · change (k ≫ F.map f) ≫ ι.app Y = 𝟙 _ ≫ ι.app Y
    rw [Category.assoc, sq, ← Category.assoc, hk, hg, Category.id_comp]

/-- If internal duality reverses degree bounds, an isomorphism after
lower truncation becomes an isomorphism after the opposite upper truncation. -/
theorem isIso_truncLE_dual_of_truncGE
    {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    [MonoidalCategory (DerivedCategory B)] [BraidedCategory (DerivedCategory B)]
    [MonoidalClosed (DerivedCategory B)]
    (hd : ∀ (n : ℤ) (Y : DerivedCategory B), Y.IsLE n →
      (((internalHom.flip).obj (𝟙_ (DerivedCategory B))).obj (op Y)).IsGE (-n))
    {X Z : DerivedCategory B} (f : X ⟶ Z) (n : ℤ)
    (hf : IsIso ((DerivedCategory.TStructure.t.truncGE (-n)).map f)) :
    let D := (internalHom.flip).obj (𝟙_ (DerivedCategory B))
    IsIso ((DerivedCategory.TStructure.t.truncLE n).map (D.map f.op)) := by
  intro D
  obtain ⟨e, he⟩ := exists_dualHom_equiv (D := DerivedCategory B)
  apply isIso_truncLE_of_postcomp
  intro Y hY
  have : (D.obj (op Y)).IsGE (-n) := hd n Y hY
  have hb := Stacks.Cohomology.RelativeExtCanonical.bijective_comp_of_isIso_truncGE_map
    f (-n) hf (D.obj (op Y))
  constructor
  · intro g k h
    apply (e Z Y).injective
    apply hb.1
    change f ≫ e Z Y g = f ≫ e Z Y k
    rw [← he, ← he]
    exact congrArg (e X Y) h
  · intro g
    obtain ⟨a, ha⟩ := hb.2 (e X Y g)
    refine ⟨(e Z Y).symm a, (e X Y).injective ?_⟩
    change e X Y ((e Z Y).symm a ≫ D.map f.op) = _
    rw [he, Equiv.apply_symm_apply]
    exact ha

/-- A triangulated functor preserving upper bounds, followed by duality
reversing those bounds, turns lower truncation into an isomorphism through
the opposite degree. -/
theorem isIso_truncLE_dual_pullback_projection
    {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    [MonoidalCategory (DerivedCategory B)] [BraidedCategory (DerivedCategory B)]
    [MonoidalClosed (DerivedCategory B)]
    (L : DerivedCategory A ⥤ DerivedCategory B) [L.CommShift ℤ] [L.IsTriangulated]
    (hL : ∀ (n : ℤ) (X : DerivedCategory A), X.IsLE n → (L.obj X).IsLE n)
    (hd : ∀ (n : ℤ) (Y : DerivedCategory B), Y.IsLE n →
      (((internalHom.flip).obj (𝟙_ (DerivedCategory B))).obj (op Y)).IsGE (-n))
    (X : DerivedCategory A) (n : ℤ) :
    let D := (internalHom.flip).obj (𝟙_ (DerivedCategory B))
    IsIso ((DerivedCategory.TStructure.t.truncLE n).map
      (D.map (L.map ((DerivedCategory.TStructure.t.truncGEπ (-n)).app X)).op)) := by
  intro D
  have := DerivedCategory.TStructure.t.isIso_truncGE_map_truncGEπ_app (-n) (-n) le_rfl X
  exact isIso_truncLE_dual_of_truncGE hd _ n
    (Stacks.isIso_truncGE_map_map_of_isIso_truncGE_map L (fun X n => hL n X)
      ((DerivedCategory.TStructure.t.truncGEπ (-n)).app X) (-n))

set_option backward.isDefEq.respectTransparency false in
/-- The dual of the conormal comparison for a chart is invertible on
cohomology through degree one, after derived pullback to the flat site. -/
theorem isIso_normalChartDual_homology {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (v : Sheaf.RingedToposMorphism R S)
    {M G : SheafOfModules.{w} (ringCatSheaf R)} {d : M ⟶ G}
    {X : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))}
    (chart : NormalChartTransitivityData d X) :
    letI := derived_monoidal_structure S
    letI := (derivedSheafMonoidalClosed S).some
    let dual := (Sheaf.ringedToposTotalLeftPullback R S v).op ⋙
      (internalHom.flip).obj (𝟙_ _)
    ∀ i : ℤ, i ≤ 1 → IsIso ((DerivedCategory.homologyFunctor _ i).map
      (dual.map chart.conormalMap.op)) := by
  let := derived_monoidal_structure S
  let := derived_symmetric_monoidal_tensor S
  let := (derivedSheafMonoidalClosed S).some
  intro dual i hi
  let L := Sheaf.ringedToposTotalLeftPullback R S v
  have hs := Sheaf.ringedToposTotalLeftPullback_structures R S v
  have ht : ∃ _ : L.CommShift ℤ, L.IsTriangulated := hs.1
  obtain ⟨_, _⟩ := ht
  obtain ⟨e, he⟩ := chart.transitivityComparison.exists_truncation_iso
  rw [he, op_comp, Functor.map_comp, Functor.map_comp]
  have h := isIso_truncLE_dual_pullback_projection L hs.2.1 (dmStackDualRHomBounded S) X 1
  have h' : IsIso ((DerivedCategory.homologyFunctor _ i).map
      (dual.map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app X).op)) :=
    (Stacks.DerivedTruncation.isIso_truncLE_map_iff_forall_isIso_homologyMap _ 1).mp h i hi
  infer_instance

end HodgeAtoms.Stack

