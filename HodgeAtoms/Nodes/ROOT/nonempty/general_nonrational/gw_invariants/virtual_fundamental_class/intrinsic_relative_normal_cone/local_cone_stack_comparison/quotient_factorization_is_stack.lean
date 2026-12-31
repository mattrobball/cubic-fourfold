module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_quotient_substack_public.NormalConeFactors_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_isStack

@[expose] public noncomputable section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w v u

/-- A quotient object's map to the target factors through a subsheaf if it does
so after a cover. Consequently the full quotient subpseudofunctor is a stack. -/
@[blueprint "quotient_factorization_is_stack"]
theorem quotientFactorization_isStack {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)
    (H : Sheaf J (Type w)) (j : H.obj ⟶ B.obj ⋙ forget AddCommGrpCat) [Mono j] :
    (normalConeQuotientSubstack J A B d H.obj (fun T => j.app (op T))).IsStack J := by
  let P := normalConeObjectProperty J A B d H.obj (fun T => j.app (op T))
  have : P.IsClosedUnderMapObj :=
    ⟨fun {_ _ x} hx f =>
      (normalConeObjectProperty_prop J A B d H.obj (fun T => j.app (op T)) _ _).mpr
        (NormalConeFactors_pullback J A B d H.obj
          (fun T => j.app (op T)) f.as.unop x
          ((normalConeObjectProperty_prop J A B d H.obj (fun T => j.app (op T)) _ _).mp hx))⟩
  have := abelianQuotientStack_isStack J A B d
  have groupoid : ∀ T : Cᵒᵖ, IsGroupoid ((abelianQuotientStack J A B d).obj ⟨T⟩) := by
    intro T
    change IsGroupoid (sliceQuotientObjects J A B d T.unop)
    infer_instance
  change P.fullsubcategory.IsStack J
  apply (HodgeAtoms.SmoothArtin.fullsubcategory_isStack_iff J groupoid P).2
  intro U x R hR localFactor
  rw [normalConeObjectProperty_prop]
  have hB : Presieve.IsSheaf J (B.obj ⋙ forget AddCommGrpCat) :=
    Presieve.isSheaf_iso J (Functor.isoWhiskerLeft B.obj AddCommGrpCat.coyonedaObjIsoForget)
      (B.2 (AddCommGrpCat.of (ULift.{w} ℤ)))
  have hImage : Presieve.IsSheaf J (Subfunctor.range j).toFunctor :=
    Presieve.isSheaf_iso J (asIso (Subfunctor.toRange j))
      ((isSheaf_iff_isSheaf_of_type J _).mp H.2)
  have sectionLifts (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) :
      ∃ s : H.obj.obj (op W.left), j.app (op W.left) s = x.toB W p := by
    apply ((Subfunctor.range j).isSheaf_iff hB).mp hImage
    refine J.superset_covering ?_ (J.pullback_stable W.hom hR)
    intro T g hg
    rcases (normalConeObjectProperty_prop J A B d H.obj (fun T => j.app (op T)) _ _).mp
      (localFactor (g ≫ W.hom) hg) with ⟨lift, fac, _⟩
    let V : Over T := Over.mk (𝟙 T)
    let W' := (Over.map (g ≫ W.hom)).obj V
    let arrow : W' ⟶ W := Over.homMk g (by simp [W', V])
    let restricted := x.torsor.sheaf.obj.map arrow.op p
    refine ⟨lift V restricted, ?_⟩
    exact (fac V restricted).trans (x.toB_natural arrow p).symm
  choose lift fac using sectionLifts
  refine ⟨lift, fac, ?_⟩
  intro W W' h p
  apply (CategoryTheory.mono_iff_injective (j.app (op W'.left))).1 inferInstance
  rw [fac, NatTrans.naturality_apply, fac]
  exact (x.toB_natural h p).symm

end HodgeAtoms.Stack
