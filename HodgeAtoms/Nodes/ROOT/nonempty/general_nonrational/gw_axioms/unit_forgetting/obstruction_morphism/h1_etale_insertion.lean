module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_public.hasStableMapForgettingGeometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.prestable_extra_mark_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_public.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.slice_comparison_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.coherent_slice_comparison_of_total

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.comparison_elim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_vanishing.expected_support.square_extra
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack


set_option backward.isDefEq.respectTransparency false in
private theorem forgettingEtaleOfTotal {S : Scheme.{0}}
    {n : ℕ} :
    let F := (universalPrestableCurve.{0} n).over S
    let G := prestableCurveStack (n+1) S
    ∀ {X Z : SchPseudofunctor.{0}} (I : X ⟶ Z)
    (hF : X = sliceExtension F) (hG : Z = sliceExtension G)
    (_het : IsRepresentableWith (HoldsViaSome @Etale) I),
    let L := eqToHom hF.symm ≫ I ≫ eqToHom hG
    (∃ (a : F ⟶ G) (z : Pseudofunctor.CoGrothendieck.map L ⋙ sliceExtensionTotalComparison G ≅
          sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.map a),
      (∀ x, (Pseudofunctor.CoGrothendieck.forget G).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison F).obj x).base) (z.hom.app x)) ∧ IsPrestableExtraMarkMorphism a) →
    ∃ a : F ⟶ G, IsPrestableExtraMarkMorphism a ∧
      IsRepresentableWith (HoldsViaSome @Etale) (sliceExtensionMap a) := by
  intro F G X Z I hF hG het L h
  subst X Z
  obtain ⟨a,z,hz,ha⟩ := h
  obtain ⟨e⟩ := iso_of_isCoherentSliceComparison rfl rfl (Iso.refl a)
    (coherentSliceComparison_of_total a L z hz) (sliceMap_isCoherentSliceComparison a)
  have eI : I ≅ L := (ρ_ I).symm ≪≫ (λ_ (I ≫ 𝟙 _)).symm
  exact ⟨a, ha, isRepresentableWith_of_iso (eI ≪≫ e) het⟩


set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The geometric hypothesis supplies an insertion whose canonical slice
extension is representable étale independently of the POT presentations. -/
theorem forgettingEtaleInsertionOfGeometry
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n)
    (h : hasStableMapForgettingGeometry Y n β hStable) :
    let S := Spec (.of ℂ)
    ∃ a : (universalPrestableCurve.{0} n).over S ⟶ prestableCurveStack (n+1) S,
      IsPrestableExtraMarkMorphism a ∧ IsRepresentableWith (HoldsViaSome @Etale)
        (sliceExtensionMap a) := by
  intro S
  have hO := (hasStableMapForgettingGeometry_eq Y n β hStable).mp h
  let R := ∃ a : (universalPrestableCurve.{0} n).over S ⟶ prestableCurveStack (n+1) S,
    IsPrestableExtraMarkMorphism a ∧ IsRepresentableWith (HoldsViaSome @Etale)
      (sliceExtensionMap a)
  suffices hR : stableMapUniversalSquareWith Y n β (some (fun {_ _} _ _ => R)) from
    stableMapUniversalSquareWith_extra_elim _ hR (fun {_ _} _ _ e => e)
  refine stableMapUniversalSquareWith_elimComparison hO ?_
  intro B C p q hh iU absU hN _
  refine stableMapUniversalSquareWith_extra_elim _ hN ?_
  intro B' C' p' q' hP
  refine hP.elim fun _ hP1 => hP1.elim fun _ hP2 => hP2.elim fun _ hP3 =>
    hP3.elim fun _ hP4 => hP4.elim fun i hP5 => hP5.elim fun _ hP6 =>
    hP6.elim fun _ hP7 => hP7.elim fun _ hP8 => hP8.elim fun hF hP9 =>
    hP9.elim fun hG hP10 => ?_
  have het := hP10.2.2.2.2.2.2
  exact forgettingEtaleOfTotal (S := S) (n := n) i.left hF hG het hP10.2.1

end HodgeAtoms.Stack
