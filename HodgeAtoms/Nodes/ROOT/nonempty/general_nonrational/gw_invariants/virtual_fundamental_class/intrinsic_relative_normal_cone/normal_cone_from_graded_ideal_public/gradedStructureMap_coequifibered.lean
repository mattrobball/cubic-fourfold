module
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.graded_structure_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.associated_graded_away
import TauCeti.AlgebraicGeometry.RelativeSpec.BaseChange
import TauCeti.AlgebraicGeometry.NormalCone.Pullback
public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

attribute [local instance] CategoryTheory.uliftCategory

open AlgebraicGeometry CategoryTheory Limits Polynomial



section
variable {P : Scheme.{u}}

/-- The concrete graded structure map is coequifibered after restriction to the affine Zariski
site. Thus on every basic-open inclusion, the graded ring is the localization of the graded ring
on the ambient affine open at the degree-zero class of the defining section. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.graded_presheaf_coequifibered"]
theorem gradedStructureMap_coequifibered (I : P.IdealSheafData) :
    (Functor.whiskerLeft affineZariskiSiteToInducedOpens.op
      (gradedStructureMap I)).Coequifibered := by
  refine Scheme.AffineZariskiSite.coequifibered_iff_forall_isLocalizationAway.mpr ?_
  intro U f
  have hB : IsLocalization.Away f Γ(P, P.basicOpen f) := U.property.isLocalization_basicOpen f
  have hJ : (I.ideal ⟨U.val, U.property⟩).map (algebraMap Γ(P, U.val) Γ(P, P.basicOpen f)) =
      I.ideal ⟨P.basicOpen f, (U.property.basicOpen f)⟩ := by
    have h := I.map_ideal_basicOpen ⟨U.val, U.property⟩ f
    have h1 : (P.presheaf.map (homOfLE (P.basicOpen_le f)).op).hom =
        algebraMap Γ(P, U.val) Γ(P, P.basicOpen f) := rfl
    rw [h1] at h
    exact h
  have hgr := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.associatedGraded_isLocalizationAway (A := Γ(P, U.val)) (B := Γ(P, P.basicOpen f)) (J := I.ideal ⟨U.val, U.property⟩) (J' := I.ideal ⟨P.basicOpen f, (U.property.basicOpen f)⟩) (f := f) hJ
  -- Identify the goal with `hgr`.
  exact hgr


end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
