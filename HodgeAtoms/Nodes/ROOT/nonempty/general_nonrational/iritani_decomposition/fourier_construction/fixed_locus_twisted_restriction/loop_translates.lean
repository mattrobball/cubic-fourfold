module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_relative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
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
local notation "S₀" => Spec (CommRingCat.of ℂ)

open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "cm(" x ")" => CoGrothendieck.map x
local notation "tot" => HodgeAtoms.markedCurveTotalMap

/-- Evaluate a lifted symmetry on the universal map in the prestable chart. -/
theorem bigJFixed_loop_translates {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {P : PrestableTheory Y n β} (μ : P.CurveModel)
    (T : Grp (Over S₀)) [ModObj T.X Y.over] {S : Scheme.{0}}
    (x : ob((stableMapDMRealization Y n β).X,S))
    (l : (ap(P.p,S)).obj x ⟶ (ap(P.p,S)).obj x)
    (a : ∀ V : Scheme.{0}, (V ⟶ S) → ob(schemeStack T.X.left,V)) :
    let z := CoGrothendieck.mk S x
    let u := (stableMapFamily Y n β).obj z
    ∀ (g : u.base ⟶ T.X) (E : (stableMapCurve Y n β).obj z ⟶ (stableMapCurve Y n β).obj z),
    (∀ V t, (a V t).down.as = t ≫ eqToHom (stableMapFamily_base z).symm ≫ g.left) →
    tot (cm(μ.b).map ((CoGrothendieck.ι (St P.B) S).map l)) ≫ (μ.total z).hom =
      (μ.total z).hom ≫ yoneda.map E →
    E ≫ u.fiber.of.obj.map = u.fiber.of.obj.map ≫
      ((TargetPresheafAction.ofModObj T Y.over).act u.base g⁻¹).hom →
    bigJFixed_prefix_translates (Y := Y) (schemeTargetAction T Y.over).choose a
      (μ.family ((ap(P.p,S)).obj x)).space.hom.hom
      (μ.domainValue x (𝟙 _)) (μ.domainValue x l) := by
  intro z u g E ha hE hf
  have h : (μ.familyMap l).hom ≫ (μ.total z).hom = (μ.total z).hom ≫ yoneda.map E := by
    rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι] at hE
    exact (congrArg (· ≫ (μ.total z).hom)
      (HodgeAtoms.markedCurveTotalMap_ι ((ap(μ.b,S)).map l)).symm).trans hE
  have hi {r : ob(P.B,S)} : (μ.familyMap (𝟙 r)).hom = 𝟙 _ := by
    simp [CurveStackModel.familyMap, familyHom_id]
  have hk : (μ.familyMap (inv l)).hom ≫ (μ.familyMap l).hom = 𝟙 _ := by
    have hc : (μ.familyMap (inv l ≫ l)).hom =
        (μ.familyMap (inv l)).hom ≫ (μ.familyMap l).hom := by
      simp only [CurveStackModel.familyMap,CategoryTheory.Functor.map_comp,familyHom_comp]
      rfl
    rw [← hc,IsIso.inv_hom_id,hi]
  unfold PrestableTheory.CurveModel.domainValue
  simp only [IsIso.inv_id,hi,Category.id_comp]
  exact bigJFixed_loop_relative Y T u.base g (stableMapFamily_base z) a ha _
    (μ.total z).hom u.fiber.of.obj.map (by rw [u.fiber.of.obj.w]; exact μ.total_base z)
    _ _ hk E h hf
end HodgeAtoms.Stack
