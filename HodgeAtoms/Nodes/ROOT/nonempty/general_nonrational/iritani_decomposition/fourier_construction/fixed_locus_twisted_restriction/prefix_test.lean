module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_natural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "ap(" f "," S ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op S⟩)
local notation "ob(" A "," S ")" => (St A).obj ⟨op S⟩
local notation "pt(" e "," S "," x ")" => ((e).hom.as.app ⟨op S⟩).toNatTrans.app x
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "U(" T ")" => twoFibreProductStack (PrestableTheory.p T) (PrestableTheory.q T)

open CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "tot(" m "," d "," f ")" => HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map ((d).vcomp (m).b)).map f)

/-- A relation between two natural maps on all sections of all fibres
can be tested at an arbitrary point of the total curve over the base. -/
theorem bigJFixed_prefix_test {Q : StackInGroupoids.{0}} {n : ℕ}
    (D : St Q ⟶ markedCurveStack.{0} n) {Y : Scheme.{0}}
    (A B : ∀ w : CoGrothendieck (St Q),
      (familyOf ((CoGrothendieck.map D).obj w).fiber).space.left.obj ⟶ yoneda.obj Y)
    (hA : ∀ {z w} (f : z ⟶ w),
      HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map D).map f) ≫ A w = A z)
    (hB : ∀ {z w} (f : z ⟶ w),
      HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map D).map f) ≫ B w = B z)
    (w : CoGrothendieck (St Q)) {V : Scheme.{0}} (t : V ⟶ w.base)
    (k : yoneda.obj V ⟶ (familyOf ((CoGrothendieck.map D).obj w).fiber).space.left.obj)
    (hk : k ≫ (familyOf ((CoGrothendieck.map D).obj w).fiber).space.hom.hom = yoneda.map t) :
    let z := CoGrothendieck.mk V (((St Q).map t.op.toLoc).toFunctor.obj w.fiber)
    ∃ r : SplitEpi (familyOf ((CoGrothendieck.map D).obj z).fiber).space.hom,
      k ≫ A w = r.section_.hom ≫ A z ∧ k ≫ B w = r.section_.hom ≫ B z := by
  intro z
  let f : z ⟶ w := ⟨t,𝟙 _⟩
  let g := (CoGrothendieck.map D).map f
  have h := (HodgeAtoms.markedCurveTotalMap_cartesian g).1
  have e : k ≫ (familyOf ((CoGrothendieck.map D).obj w).fiber).space.hom.hom =
      𝟙 (yoneda.obj V) ≫ yoneda.map g.base := hk.trans (Category.id_comp _).symm
  let r : SplitEpi (familyOf ((CoGrothendieck.map D).obj z).fiber).space.hom :=
    ⟨⟨h.lift k (𝟙 _) e⟩,by
      apply InducedCategory.hom_ext
      exact h.lift_snd _ _ e⟩
  have hr : r.section_.hom ≫ HodgeAtoms.markedCurveTotalMap g = k := h.lift_fst _ _ e
  refine ⟨r,?_,?_⟩
  · erw [← hA f, ← Category.assoc, hr]
    rfl
  · erw [← hB f, ← Category.assoc, hr]
    rfl
end HodgeAtoms.Stack
