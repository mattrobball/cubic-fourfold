module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_maps

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections


local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)


local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "pull(" a "," q ")" => twoFibreProductStack a q
local notation "π(" a "," q ")" => pulledCurves a q

-- Composition in the section presheaf and in the total category uses definitionally
-- equal schemes after unfolding the composite pseudonatural transformation.
set_option backward.isDefEq.respectTransparency false in
/-- Realize the points of a family after arbitrary base change in the prestable model. -/
theorem bigJFixed_section_model {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {T : PrestableTheory Y n β} (μ : T.CurveModel)
    {U : StackInGroupoids.{0}} (r : StackInGroupoids.Hom U (stableMapDMRealization Y n β).X)
    (s : ∀ z : CoGrothendieck U.toSchPseudofunctor, z.base ⟶
      (stableMapCurve Y n β).obj ((CoGrothendieck.map r).obj z))
    (hs : ∀ z, s z ≫ stableMapCurveBase ((CoGrothendieck.map r).obj z) = 𝟙 _)
    (nat : ∀ {z w} (f : z ⟶ w),
      s z ≫ (stableMapCurve Y n β).map ((CoGrothendieck.map r).map f) = f.base ≫ s w) :
    ∃ (l : StackInGroupoids.Hom U pull(T.p,T.q))
      (o : Cell(U,(stableMapDMRealization Y n β).X; r,l.vcomp π(T.p,T.q))),
      ∀ (S : Scheme.{0}) (w : U.toSchPseudofunctor.obj ⟨op S⟩),
        (μ.point T.p S (fib[l,⟨op S⟩].obj w) ≫
          μ.familyMap (fib[T.p,⟨op S⟩].map ((o.inv.as.app ⟨op S⟩).toNatTrans.app w))).hom ≫
          (μ.total ((CoGrothendieck.map r).obj ⟨S,w⟩)).hom = yoneda.map (s ⟨S,w⟩) := by
  let p (z : CoGrothendieck U.toSchPseudofunctor) :
      AlgSpace.ofScheme.obj z.base ⟶ (μ.family
        (fib[T.p,⟨op z.base⟩].obj (fib[r,⟨op z.base⟩].obj z.fiber))).space.left :=
    InducedCategory.homMk (yoneda.map (s z) ≫ (μ.total ((CoGrothendieck.map r).obj z)).inv)
  have ev (z : CoGrothendieck U.toSchPseudofunctor) :
      (p z).hom ≫ (μ.total ((CoGrothendieck.map r).obj z)).hom = yoneda.map (s z) :=
    by unfold p; simp
  have hb (z : CoGrothendieck U.toSchPseudofunctor) :
      p z ≫ (μ.family (fib[T.p,⟨op z.base⟩].obj (fib[r,⟨op z.base⟩].obj z.fiber))).space.hom = 𝟙 _ := by
    apply InducedCategory.hom_ext
    change (p z).hom ≫ (μ.family _).space.hom.hom = 𝟙 _
    erw [← μ.total_base ((CoGrothendieck.map r).obj z), ← Category.assoc, ev,
      ← yoneda.map_comp, hs z, yoneda.map_id]
    rfl
  have hn {z w : CoGrothendieck U.toSchPseudofunctor} (f : z ⟶ w) :
      (p z).hom ≫ markedCurveTotalMap
        ((CoGrothendieck.map (T.p.vcomp μ.b)).map ((CoGrothendieck.map r).map f)) =
      yoneda.map f.base ≫ (p w).hom := by
    apply (cancel_mono (μ.total ((CoGrothendieck.map r).obj w)).hom).mp
    rw [Category.assoc, μ.total_map, ← Category.assoc, ev, Category.assoc, ev,
      ← yoneda.map_comp, nat, yoneda.map_comp]
  obtain ⟨l,o,h⟩ := nodeFamilySection μ.toCurveStackModel T.p r p hb hn
  exact ⟨l,o,fun S w => by rw [h]; exact ev ⟨S,w⟩⟩

end HodgeAtoms.Stack
