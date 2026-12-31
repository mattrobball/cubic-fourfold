module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_groupoid
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map

public section

open CategoryTheory Opposite CategoryTheory.Functor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- Two arrows in a slice diagram of groupoids to a common object over
the same parameter differ by a vertical isomorphism in the slice extension. -/
theorem torsorVerticalFactor {C : Type*} [Category* C] {S : C}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {V : C} (x y : (totalProj F).Fiber V) (t : F.CoGrothendieck)
    (b : V ⟶ t.base.left) (r : x.val ⟶ t) (s : y.val ⟶ t)
    (hr : (totalProj F).IsHomLift b r) (hs : (totalProj F).IsHomLift b s) :
    ∃ i : x ≅ y, (sliceExtensionTotalComparison F).map
      ((Pseudofunctor.CoGrothendieck.ι (sliceExtension F) V).map i.hom) ≫ s = r := by
  have hr' : r.base.left = eqToHom x.property ≫ b := by
    change (totalProj F).map r = _
    rw [IsHomLift.fac' (totalProj F) b r]
    exact congrArg (eqToHom x.property ≫ ·) (Category.comp_id _)
  have hs' : s.base.left = eqToHom y.property ≫ b := by
    change (totalProj F).map s = _
    rw [IsHomLift.fac' (totalProj F) b s]
    exact congrArg (eqToHom y.property ≫ ·) (Category.comp_id _)
  let c : x.val.base.left ⟶ y.val.base.left := eqToHom x.property ≫ eqToHom y.property.symm
  have hc : c ≫ s.base.left = r.base.left := by
    unfold c
    simp only [hs', hr', Category.assoc, eqToHom_trans_assoc]
  let d : x.val.base ⟶ y.val.base :=
    Over.homMk c (by rw [← Over.w s.base, ← Category.assoc, hc, Over.w])
  have hd : r.base = d ≫ s.base := Over.OverMorphism.ext hc.symm
  let P := Pseudofunctor.CoGrothendieck.forget F
  have := hF (op y.val.base)
  have := Pseudofunctor.CoGrothendieck.isStronglyCartesian_of_isIso_fiber s
  have hr₀ : P.IsHomLift r.base r := inferInstanceAs (P.IsHomLift (P.map r) r)
  let m : x.val ⟶ y.val := IsStronglyCartesian.map P s.base s hd r
  have hm : P.IsHomLift d m := IsStronglyCartesian.map_isHomLift P s.base s hd r
  have hbase : m.base = d := by
    change P.map m = d
    rw [IsHomLift.fac' P d m]
    simp
  have hv : (totalProj F).IsHomLift (𝟙 V) m := by
    refine IsHomLift.of_fac' (totalProj F) (𝟙 V) m x.property y.property ?_
    change m.base.left = _
    rw [hbase, Category.id_comp]
    rfl
  let f : x ⟶ y := ⟨m,hv⟩
  have hg : IsGroupoid ((totalProj F).Fiber V) := sliceExtension_isGroupoid hF V
  refine ⟨asIso f,?_⟩
  exact (congrArg (· ≫ s) (sliceExtensionTotalComparison_map_vertical F f)).trans
    (IsStronglyCartesian.fac P s.base s hd r)

end HodgeAtoms.Stack
