module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom.api
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

public noncomputable section
open CategoryTheory Opposite
open Pseudofunctor.CoGrothendieck (ι)
namespace HodgeAtoms.Stack

variable {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P)

set_option backward.isDefEq.respectTransparency false in
/-- Cancelling the last scaled isomorphism in the native multiplication comparison:
from compatibility of scaling by `s * t` along `e` and then multiplying, one gets
compatibility of scaling by the restriction `u` of `s` along `a` itself. -/
theorem chartNativeMulCancel {x y w p q : P.CoGrothendieck}
    (e : x ≅ y) (s t : O.obj.obj (op y.base))
    (r d : O.obj.obj (op x.base)) (v : O.obj.obj (op w.base))
    (hr : r = O.obj.map e.hom.base.op t) (hd : d = O.obj.map e.hom.base.op (s * t))
    (a : w ⟶ (⟨x.base, (L.scalar x.base r).obj x.fiber⟩ : P.CoGrothendieck))
    (b : p ⟶ (⟨x.base, (L.scalar x.base d).obj x.fiber⟩ : P.CoGrothendieck))
    (c : q ⟶ (⟨w.base, (L.scalar w.base v).obj w.fiber⟩ : P.CoGrothendieck))
    (m : p ⟶ q) :
    let k := normalPicardScaledArrowFrom L e.hom t r hr
    let u := O.obj.map e.hom.base.op s
    let scaled (l : O.obj.obj (op x.base)) : P.CoGrothendieck :=
      ⟨x.base, (L.scalar x.base l).obj x.fiber⟩
    ∀ (hv : v = O.obj.map (a ≫ k).base.op s),
      b ≫ normalPicardScaledArrowFrom L e.hom (s * t) d hd ≫
        (ι P y.base).map ((L.scalarMul y.base s t).hom.app y.fiber) =
      m ≫ c ≫ normalPicardScaledArrowFrom L (a ≫ k) s v hv →
      ∃ (hm : d = u * r) (ha : v = O.obj.map a.base.op u),
        b ≫ eqToHom (congrArg scaled hm) ≫
          (ι P x.base).map ((L.scalarMul x.base u r).hom.app x.fiber) =
        m ≫ c ≫ normalPicardScaledArrowFrom L a u v ha := by
  intro k u scaled hv H
  obtain ⟨hm', hr', hsq⟩ := normalPicardScaledArrowFrom_mul L e.hom s t u r rfl hr
  have hm : d = u * r := hd.trans hm'.symm
  subst hm
  have ha : v = O.obj.map a.base.op u := by
    rw [hv, hr', ← CommRingCat.comp_apply, ← Functor.map_comp]
    exact rfl
  have hcomp : normalPicardScaledArrowFrom L (a ≫ k) s v hv =
      normalPicardScaledArrowFrom L a u v ha ≫
        normalPicardScaledArrowFrom L k s u hr' :=
    normalPicardScaledArrowFrom_comp L a k s u v hr' ha hv
  haveI : IsIso k := normalPicardScaledArrowFrom_isIso L e t r hr
  haveI : IsIso (normalPicardScaledArrowFrom L k s u hr') :=
    normalPicardScaledArrowFrom_isIso L (asIso k) s u hr'
  refine ⟨rfl, ha, ?_⟩
  apply (cancel_mono (normalPicardScaledArrowFrom L k s u hr')).mp
  simp only [Category.assoc, eqToHom_refl, Category.id_comp]
  rw [← hsq, ← hcomp]
  exact H

end HodgeAtoms.Stack
