module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family_section
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.total_map

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_maps

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map
public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)


local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "pull(" a "," q ")" => twoFibreProductStack a q
local notation "π(" a "," q ")" => pulledCurves a q
/-- A mark carried by a piece gives a section on that piece whose
composition with the inclusion represents the surviving mark. -/
theorem bigJFixed_surviving_section {n k : ℕ} {B C B₁ C₁ D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {q₁ : StackInGroupoids.Hom C₁ B₁}
    {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    {s₁ : StackInGroupoids.Hom B₁ (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel k q s) (m₁ : CurveStackModel n q₁ s₁)
    (γ : StackInGroupoids.Hom D B) (a : StackInGroupoids.Hom D B₁)
    (l : StackInGroupoids.Hom pull(a,q₁) pull(γ,q))
    (o : Cell(pull(a,q₁),D; π(a,q₁),l.vcomp π(γ,q)))
    (i : Fin n) (j : Fin k)
    (h : ∀ (T : Scheme.{0}) (w : (pull(a,q₁)).toSchPseudofunctor.obj ⟨op T⟩),
      let z := fib[π(a,q₁),⟨op T⟩].obj w
      m₁.point a T w = (m₁.family (fib[a,⟨op T⟩].obj z)).marking i →
      m.point γ T (fib[l,⟨op T⟩].obj w) ≫
        m.familyMap (fib[γ,⟨op T⟩].map ((o.inv.as.app ⟨op T⟩).toNatTrans.app w)) =
        (m.family (fib[γ,⟨op T⟩].obj z)).marking j) :
    ∃ (σ : StackInGroupoids.Hom D pull(a,q₁))
      (d : Cell(D,D; Pseudofunctor.StrongTrans.id D.toSchPseudofunctor,σ.vcomp π(a,q₁))),
    let c := d ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) σ o ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) σ l π(γ,q)).symm
    (∀ (T : Scheme.{0}) (z : D.toSchPseudofunctor.obj ⟨op T⟩),
      m₁.point a T (fib[σ,⟨op T⟩].obj z) ≫
        m₁.familyMap (fib[a,⟨op T⟩].map ((d.inv.as.app ⟨op T⟩).toNatTrans.app z)) =
      (m₁.family (fib[a,⟨op T⟩].obj z)).marking i) ∧
    ∀ (T : Scheme.{0}) (z : D.toSchPseudofunctor.obj ⟨op T⟩),
      m.point γ T (fib[σ.vcomp l,⟨op T⟩].obj z) ≫
        m.familyMap (fib[γ,⟨op T⟩].map ((c.inv.as.app ⟨op T⟩).toNatTrans.app z)) =
      (m.family (fib[γ,⟨op T⟩].obj z)).marking j := by
  obtain ⟨σ,sl,mL⟩ := nodeFamilySection m₁ a (K := D) (Pseudofunctor.StrongTrans.id _)
    (fun z => (m₁.family (fib[a,⟨op z.base⟩].obj z.fiber)).marking i)
    (fun z => MarkedCurveFamily.marking_comp_hom _ _) (fun {z w} f => by
      have h := markedCurveTotalMap_marking ((CoGrothendieck.map (a.vcomp m₁.b)).map
        ((CoGrothendieck.map (Pseudofunctor.StrongTrans.id D.toSchPseudofunctor)).map f)) i
      rw [Stack.markedCurveTotalMap_def] at h
      exact h)
  refine ⟨σ,sl,mL,?_⟩
  intro T z
  let w := fib[σ,⟨op T⟩].obj z
  let u := (sl.inv.as.app ⟨op T⟩).toNatTrans.app z
  let v := (o.inv.as.app ⟨op T⟩).toNatTrans.app w
  have hh := h T w
  have cancel {X Y : Family n T} (f : X ⟶ Y)
      (p : AlgSpace.ofScheme.obj T ⟶ (familyOf X).space.left)
      (hp : p ≫ (familyHom f).left = (familyOf Y).marking i) :
      p = (familyOf X).marking i := by
    let t := ((ShrinkHoms.inverse _).map f).hom.iso
    have he : (familyHom f).left ≫ t.inv.1.left = 𝟙 _ :=
      congrArg (fun g => g.1.left) t.hom_inv_id
    calc
      p = p ≫ (familyHom f).left ≫ t.inv.1.left := by rw [he, Category.comp_id]
      _ = _ := by rw [← Category.assoc, hp]; exact t.inv.2 i
  have h₁ := hh (cancel (fib[m₁.b,⟨op T⟩].map (fib[a,⟨op T⟩].map u)) _ (mL T z))
  have hc : (m.familyMap (fib[γ,⟨op T⟩].map ((𝟙 _ ≫ v) ≫ u))) =
      (m.familyMap (fib[γ,⟨op T⟩].map v)) ≫ (m.familyMap (fib[γ,⟨op T⟩].map u)) := by
    unfold CurveStackModel.familyMap
    rw [Category.id_comp, Functor.map_comp, Functor.map_comp]
    exact InducedCategory.hom_ext (familyHom_comp_left_hom _ _)
  change m.point γ T (fib[l,⟨op T⟩].obj w) ≫
    m.familyMap (fib[γ,⟨op T⟩].map ((𝟙 _ ≫ v) ≫ u)) = _
  refine (congrArg (fun t => m.point γ T (fib[l,⟨op T⟩].obj w) ≫ t) hc).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ m.familyMap (fib[γ,⟨op T⟩].map u)) h₁).trans ?_)
  exact (((ShrinkHoms.inverse _).map (fib[m.b,⟨op T⟩].map (fib[γ,⟨op T⟩].map u))).hom.iso.hom).2 j

end HodgeAtoms.Stack
