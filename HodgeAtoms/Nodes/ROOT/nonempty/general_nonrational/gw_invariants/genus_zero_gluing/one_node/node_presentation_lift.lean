module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
public meta import HodgeAtoms.Blueprint.Attr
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
set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)


local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "pull(" a "," q ")" => twoFibreProductStack a q
local notation "π(" a "," q ")" => pulledCurves a q

/-- The sections of the presented stable-map curve give a map to the pulled-back
prestable curve, with the prescribed points under the total-space comparison. -/
theorem nodePresentationLift {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {T : PrestableTheory Y n β} (μ : T.CurveModel)
    {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (U : StableMapMarkedCotangentPresentation Y n β hM)
    (A : SectionStack (stableMapCurve Y n β) stableMapCurveBase stableMapCurve_isPullback
      (U := U.U.toSchPseudofunctor) U.π) :
    ∃ (l : StackInGroupoids.Hom U.U pull(T.p,T.q))
      (o : Cell(U.U,(stableMapDMRealization Y n β).X; U.π,l.vcomp π(T.p,T.q))),
      ∀ (S : Scheme.{0}) (w : U.U.toSchPseudofunctor.obj ⟨op S⟩),
        (μ.point T.p S (fib[l,⟨op S⟩].obj w) ≫
          μ.familyMap (fib[T.p,⟨op S⟩].map ((o.inv.as.app ⟨op S⟩).toNatTrans.app w))).hom ≫
          (μ.total ((CoGrothendieck.map U.π).obj ⟨S,w⟩)).hom = yoneda.map (A.point ⟨S,w⟩).1 := by
  let p (z : CoGrothendieck U.U.toSchPseudofunctor) :
      AlgSpace.ofScheme.obj z.base ⟶ (μ.family
        (fib[T.p,⟨op z.base⟩].obj (fib[U.π,⟨op z.base⟩].obj z.fiber))).space.left :=
    InducedCategory.homMk (yoneda.map (A.point z).1 ≫ (μ.total ((CoGrothendieck.map U.π).obj z)).inv)
  have ev (z : CoGrothendieck U.U.toSchPseudofunctor) :
      (p z).hom ≫ (μ.total ((CoGrothendieck.map U.π).obj z)).hom = yoneda.map (A.point z).1 :=
    by unfold p; simp
  have hb (z : CoGrothendieck U.U.toSchPseudofunctor) :
      p z ≫ (μ.family (fib[T.p,⟨op z.base⟩].obj (fib[U.π,⟨op z.base⟩].obj z.fiber))).space.hom = 𝟙 _ := by
    apply InducedCategory.hom_ext
    change (p z).hom ≫ (μ.family _).space.hom.hom = 𝟙 _
    erw [← μ.total_base ((CoGrothendieck.map U.π).obj z), ← Category.assoc, ev,
      ← yoneda.map_comp, (A.point z).2, yoneda.map_id]
    rfl
  have hn {z w : CoGrothendieck U.U.toSchPseudofunctor} (f : z ⟶ w) :
      (p z).hom ≫ markedCurveTotalMap
        ((CoGrothendieck.map (T.p.vcomp μ.b)).map ((CoGrothendieck.map U.π).map f)) =
      yoneda.map f.base ≫ (p w).hom := by
    apply (cancel_mono (μ.total ((CoGrothendieck.map U.π).obj w)).hom).mp
    rw [Category.assoc, μ.total_map, ← Category.assoc, ev, Category.assoc, ev,
      ← yoneda.map_comp, A.point_comp, yoneda.map_comp]
  obtain ⟨l,o,h⟩ := nodeFamilySection μ.toCurveStackModel T.p U.π p hb hn
  exact ⟨l,o,fun S w => by rw [h]; exact ev ⟨S,w⟩⟩

end HodgeAtoms.Stack
