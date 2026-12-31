module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_family
public import HodgeAtoms.Nodes.def.chow.virtual_localization.equivariant_conormal_differential.base_change

public noncomputable section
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
local notation "h[" T "]" => schemeStack T
local notation "π(" a "," q ")" => pulledCurves a q

/-- The canonical arrow from a test of a scheme to its identity test. -/
def nodeChartArrow {S T : Scheme.{0}} (u : S ⟶ T) :
    (CoGrothendieck.mk S ⟨⟨u⟩⟩ : CoGrothendieck (schemeStack T).toSchPseudofunctor) ⟶
      CoGrothendieck.mk T ⟨⟨𝟙 T⟩⟩ :=
  ⟨u, eqToHom (by change (⟨⟨u⟩⟩ : ULift (Discrete (S ⟶ T))) = ⟨⟨u ≫ 𝟙 T⟩⟩; rw [Category.comp_id])⟩

variable {n : ℕ} {B C D : StackInGroupoids.{0}} {q : StackInGroupoids.Hom C B}
    {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B)
    {T : Scheme.{0}} (d : StackInGroupoids.Hom (schemeStack T) D)

/-- A chart for the pulled curve over a scheme given by an étale neighbourhood of a test.
The comparison cell is recorded since every section is read relative to that cell. -/
structure NodeChartRepresentation {U X : Scheme.{0}} (u : U ⟶ T) (p : X ⟶ U)
    (f : yoneda.obj X ⟶ (m.family (fib[a,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.left.obj) where
  v : StackInGroupoids.Hom (schemeStack X) (twoFibreProductStack a q)
  cell : Cell(schemeStack X,D; v.vcomp π(a,q),
    (schemeStackMap p).vcomp ((schemeStackMap u).vcomp d))
  cart : IsTwoCartesianWithCell (F := twoFibreProductStack a q) (X := D)
    (F' := schemeStack X) (X' := schemeStack U)
    π(a,q) ((schemeStackMap u).vcomp d) v (schemeStackMap p) cell
  value : ∀ (S : Scheme.{0}) (k : S ⟶ X),
    (m.point a S (fib[v,⟨op S⟩].obj ⟨⟨k⟩⟩)).hom ≫
      (m.familyMap (fib[a,⟨op S⟩].map ((cell.hom.as.app ⟨op S⟩).toNatTrans.app ⟨⟨k⟩⟩))).hom ≫
        HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a.vcomp m.b)).map
          ((CoGrothendieck.map d).map (nodeChartArrow ((k ≫ p) ≫ u)))) =
        yoneda.map k ≫ f

end HodgeAtoms.Stack
