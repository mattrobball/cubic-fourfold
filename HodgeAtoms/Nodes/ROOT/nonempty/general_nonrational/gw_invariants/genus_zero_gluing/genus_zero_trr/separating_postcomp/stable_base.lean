module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.iff.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_postcomp.section_family

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The object `x` over the scheme `T`, in the total category. -/
local notation "at(" T "," x ")" => CoGrothendieck.mk T x
set_option quotPrecheck false in
/-- The value of a map of stacks at an object over `T`. -/
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x
set_option quotPrecheck false in
/-- The value of an arrow between maps of stacks at an object over `T`. -/
local notation "cell(" c "," T "," x ")" =>
  (Cat.Hom₂.toNatTrans (Pseudofunctor.StrongTrans.Modification.app (Pseudofunctor.StrongTrans.Hom.as c) ⟨op T⟩)).app x

/-- Composition with a map of targets keeps the structure map of the base of a family of stable maps. -/
theorem stableMapFamily_base_hom_of_postcomp {Y A : SmoothProjectiveComplexVariety} (j : Y.over ⟶ A.over) {n : ℕ}
    {β : H₂(Y)} {d : H₂(A)} (g : StackOver.Hom M(Y,n,β) M(A,n,d)) (hg : QrrFlowGRRPostcomp j g)
    (z : CoGrothendieck M(Y,n,β).X.toSchPseudofunctor) :
    ∃ h, eqToHom h ≫ ((stableMapFamily A n d).obj ((CoGrothendieck.map g.left).obj z)).base.hom =
      ((stableMapFamily Y n β).obj z).base.hom := by
  obtain ⟨-, b, hb, -⟩ := (qrrFlowGRRPostcomp_iff j g).1 hg
  refine of_functor_comp_values (CoGrothendieck.map g.left) (stableMapFamily A n d)
    (fun R _ => ∀ z, ∃ h, eqToHom h ≫ (R z).base.hom = ((stableMapFamily Y n β).obj z).base.hom) (fun z => ?_) z
  obtain ⟨h, e⟩ := hb z
  exact ⟨h, (congrArg (· ≫ _) e.symm).trans (Over.w (b z).hom)⟩

end HodgeAtoms
