module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_fiber_contraction
public import TauCeti.AlgebraicGeometry.Morphisms.Contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat_uniqueness
import StacksFrontier.Deformation.Examples.Geometric.SchemeMorphismSourceLift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_retarget
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.injective_stability

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- An extra-mark modification of genus-zero curves is a contraction over any base.
Use the old curve itself as target to obtain stability without additional marks. -/
@[blueprint "HodgeAtoms.Stack.extraMark_isContraction"]
theorem extraMark_isContraction {S V : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q (n + 1)) (G : PrestableMap q n)
    (hF : GenusZero F.curve.toBase) (hG : GenusZero G.curve.toBase)
    (r : F.curve.total ⟶ G.curve.total) (hb : r ≫ G.curve.toBase = F.curve.toBase)
    (δ : S ⟶ G.curve.total) (hδ : δ ≫ G.curve.toBase = 𝟙 S)
    (hx : extraMarkFiberDescription (Nat.succ_pos n) F G (Iso.refl V) r hb δ hδ) :
    IsContraction r := by
  let B : PrestableMap G.curve.toBase n := ⟨G.curve, 𝟙 _, Category.id_comp _⟩
  let A : PrestableMap G.curve.toBase (n + 1) :=
    ⟨F.curve, r ≫ 𝟙 _, by rw [Category.comp_id, hb]⟩
  have hs : B.IsStableMap := isStableMap_of_universallyInjective B
    (show UniversallyInjective (𝟙 G.curve.total) from inferInstance)
  have h := isForgottenMarkFiberContraction_of_extraMarkFiberDescription A B hF hG hs
    r hb δ hδ (extraMarkFiberDescription_retarget F G r hb δ hδ hx (𝟙 _) (Category.id_comp _))
  have hi := isIso_unitToPushforwardUnit_of_isForgottenMarkFiberContraction h hF hG
  have : IsProper (r ≫ G.curve.toBase) := by rw [hb]; infer_instance
  have : IsProper r := IsProper.of_comp r G.curve.toBase
  exact { isIso_app := Stacks.AlgebraicGeometry.Scheme.isIso_app_of_isIso_unitToPushforwardUnit r hi }

end HodgeAtoms.Stack
