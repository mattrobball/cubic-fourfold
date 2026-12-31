module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
public import HodgeAtoms.Nodes.«def».stack_layer.two_cell_total
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.isom_pointwise_comp
import StacksFrontier.CategoryTheory.Sites.Simplicial.TotalContinuousMorphism

/-!
# The points of a scheme over `S` in the total category of its stack
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Stack.StacksBridge
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] CategoryTheory.uliftCategory

/-- An arrow of the total category of the stack of a scheme over a map of test schemes. -/
def stackArrow {N V W : Scheme.{u}} (f : V ⟶ W) (a : V ⟶ N) (b : W ⟶ N) (h : f ≫ b = a) :
    (⟨V, mapObj a⟩ : (schemeStack N).toSchPseudofunctor.CoGrothendieck) ⟶ ⟨W, mapObj b⟩ :=
  ⟨f, eqToHom ((congrArg mapObj h.symm).trans (schemeStack_map_toLoc_mapObj f.op b).symm)⟩

theorem stackArrow_base {N V W : Scheme.{u}} (f : V ⟶ W) (a : V ⟶ N) (b : W ⟶ N)
    (h : f ≫ b = a) : (stackArrow f a b h).base = f := by
  unfold stackArrow
  rfl

/-- The points of a scheme `Q` over `S`, with values in schemes over `S`, as objects of the total
category of the stack of `Q`. -/
noncomputable def stackPoints {S : Scheme.{u}} (Q : Over S) :
    Over Q ⥤ (schemeStack Q.left).toSchPseudofunctor.CoGrothendieck where
  obj a := ⟨a.left.left, mapObj a.hom.left⟩
  map {a b} f := stackArrow f.left.left a.hom.left b.hom.left
    (congrArg CommaMorphism.left (Over.w f))
  map_id a := Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl
    (HodgeAtoms.schemeStack_hom_subsingleton _ _ _)
  map_comp f g := Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl
    (HodgeAtoms.schemeStack_hom_subsingleton _ _ _)

theorem stackPoints_obj {S : Scheme.{u}} (Q : Over S) (a : Over Q) :
    (stackPoints Q).obj a = ⟨a.left.left, mapObj a.hom.left⟩ := by
  unfold stackPoints
  rfl

theorem stackPoints_map {S : Scheme.{u}} (Q : Over S) {a b : Over Q} (f : a ⟶ b) :
    HEq ((stackPoints Q).map f) (stackArrow f.left.left a.hom.left b.hom.left
      (congrArg CommaMorphism.left (Over.w f))) := by
  unfold stackPoints
  rfl

/-- The restriction of an isomorphism between values of two maps along `f` commutes with the
restriction arrows of the total category. -/
theorem transpIso_total_square {G : SchPseudofunctor.{u}} {S₁ S₂ X Z : Scheme.{u}}
    (α : (schemeStack S₁).toSchPseudofunctor ⟶ G) (β : (schemeStack S₂).toSchPseudofunctor ⟶ G)
    (f : Z ⟶ X) (p : X ⟶ S₁) (q : X ⟶ S₂)
    (i : (α.app ⟨op X⟩).toFunctor.obj (mapObj p) ≅ (β.app ⟨op X⟩).toFunctor.obj (mapObj q)) :
    (Pseudofunctor.CoGrothendieck.ι G Z).map (transpIso (α := α) (β := β) f i).hom ≫
        (Pseudofunctor.CoGrothendieck.map β).map (stackArrow f (f ≫ q) q rfl) =
      (Pseudofunctor.CoGrothendieck.map α).map (stackArrow f (f ≫ p) p rfl) ≫
        (Pseudofunctor.CoGrothendieck.ι G X).map i.hom := by
  unfold stackArrow
  change (Pseudofunctor.CoGrothendieck.ι G Z).map _ ≫ (⟨f, _⟩ : (_ : G.CoGrothendieck) ⟶
      (Pseudofunctor.CoGrothendieck.ι G X).obj ((β.app ⟨op X⟩).toFunctor.obj (mapObj q))) =
    (⟨f, _⟩ : (_ : G.CoGrothendieck) ⟶
      (Pseudofunctor.CoGrothendieck.ι G X).obj ((α.app ⟨op X⟩).toFunctor.obj (mapObj p))) ≫
      (Pseudofunctor.CoGrothendieck.ι G X).map i.hom
  rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_comp_eq,
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.comp_ι_map_eq]
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  have key : ∀ {S : Scheme.{u}} (t : (schemeStack S).toSchPseudofunctor ⟶ G) (p : X ⟶ S)
      (e : mapObj (f ≫ p) =
        ((schemeStack S).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (mapObj p)),
      (t.app ⟨op Z⟩).toFunctor.map (eqToHom e) ≫
        (t.naturality f.op.toLoc).hom.toNatTrans.app (mapObj p) = (appCompIso t f p).hom := by
    intro S t p e
    rw [← eqToHom_congrArg_mapObj_comp_appCompIso_hom t f p, CategoryTheory.eqToHom_map,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [transpIso_hom]
  erw [key β q, key α p]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, eqToHom_refl]
  all_goals exact (schemeStack_map_toLoc_mapObj f.op _).symm

end HodgeAtoms
