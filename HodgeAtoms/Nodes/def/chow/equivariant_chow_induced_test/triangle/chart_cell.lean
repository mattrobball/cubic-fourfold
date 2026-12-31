module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_cocone
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_labelled_charts
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.extend
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.chart_cover
public import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square
import TauCeti.CategoryTheory.FiberedCategory.Grothendieck
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Fibrewise
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.pseudofunctor_is_stack_iff_forget
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map

public section
open CategoryTheory Opposite AlgebraicGeometry Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{u}}

/-- Convert the fibre and descent conditions of a slice stack into the
corresponding properties of its total category. -/
theorem sliceStack_fibred_total (X : FppfSliceStack S) :
    Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (CoGrothendieck.forget X.val) ∧
    Stacks.CategoryTheory.Functor.IsStack (CoGrothendieck.forget X.val)
      (Scheme.fppfTopology.over S) := by
  let : ∀ U : Over S, IsGroupoid (X.val.obj ⟨op U⟩) := fun U => X.property.1 (op U)
  exact ⟨Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.mk'
    ((Functor.isFiberedInGroupoids_iff (CoGrothendieck.forget X.val)).mp inferInstance).2,
    (pseudofunctor_isStack_iff_forget X.val _).mp X.property.2⟩

/-- A vertical comparison on the split chart of the source determines a
cell of stack maps with exactly those components on split objects. -/
theorem markedChart_extend_cell (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (Z : FppfSliceStack S) :
    let P := stackActionQuotientSlicePresentation G X A
    ∀ (I : A.action.Grothendieckᵒᵖ ⥤ P.1.CoGrothendieck) [I.Full] [I.Faithful],
    I ⋙ CoGrothendieck.forget P.1 =
      (Pseudofunctor.Grothendieck.forget A.action ⋙
       CategoryTheory.Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).op ⋙ unopUnop (Over S) →
    (∀ t, (∃ s : (P.2.val.functor.obj t).base.base ⟶
       ((torsorTotalSpace G).obj (P.2.val.functor.obj t).base).X,
       s ≫ (P.2.val.functor.obj t).base.fiber.π = 𝟙 _) → I.essImage t) →
    ∀ (a b : P.1 ⟶ Z.val) (i : I ⋙ CoGrothendieck.map a ≅ I ⋙ CoGrothendieck.map b),
    (∀ t, (i.hom.app t).base = 𝟙 (I.obj t).base) →
    ∃ (compIso : CoGrothendieck.map a ≅ CoGrothendieck.map b) (j : a ≅ b),
      (∀ t, compIso.hom.app (I.obj t) = i.hom.app t) ∧
      ∀ (U : Over S) (x : P.1.obj ⟨op U⟩),
        (CoGrothendieck.ι Z.val U).map ((j.hom.as.app ⟨op U⟩).toNatTrans.app x) =
          compIso.hom.app ⟨U, x⟩ := by
  intro P I _ _ hI hs a b i hi
  have hp := (sliceStack_fibred_total (stackActionQuotientSliceStack G X A)).1
  obtain ⟨hq, hZ⟩ := sliceStack_fibred_total Z
  have hf := labelledChart_fibered A (CoGrothendieck.forget P.1) hp I hI
  have hc := markedChart_cover G X A _ hp P.2.val.functor P.2.property I hf hs
  obtain ⟨compIso, hv, he⟩ := extend_vertical_chart _ _ _ hp hq hZ I hf hc
    (CoGrothendieck.map a) (CoGrothendieck.map b) rfl rfl i (fun t =>
      IsHomLift.of_fac' _ _ _ rfl rfl (by simp only [eqToHom_refl, Category.comp_id]; exact hi t))
  obtain ⟨j, hj⟩ := exists_strongTransIso_of_total a b compIso (fun t => by
    have ht : (CoGrothendieck.forget Z.val).IsHomLift (𝟙 t.base) (compIso.hom.app t) := hv t
    have hh := IsHomLift.fac' (CoGrothendieck.forget Z.val) (𝟙 t.base) (compIso.hom.app t)
    change (compIso.hom.app t).base = eqToHom (show t.base = t.base from rfl) ≫
      𝟙 t.base ≫ eqToHom (show t.base = t.base from rfl) at hh
    simpa only [eqToHom_refl, Category.id_comp] using hh)
  exact ⟨compIso, j, he, hj⟩
end HodgeAtoms.Stack
