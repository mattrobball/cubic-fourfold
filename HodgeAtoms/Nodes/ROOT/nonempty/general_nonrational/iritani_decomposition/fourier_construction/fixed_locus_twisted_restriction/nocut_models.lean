module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.vertical_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_bases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option quotPrecheck false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
attribute [local irreducible] stableMapDMRealization TauCeti.Stack.twoFiberProduct.fst TauCeti.Stack.twoFiberProduct.snd

open Pseudofunctor (CoGrothendieck)

/-- From the pointwise comparison of families of stable maps, obtain a cartesian
comparison of the universal curves and the specified postcomposition of targets. -/
theorem bigJFixed_nocut_models {Y F : SmoothProjectiveComplexVariety} (i : F.over ⟶ Y.over)
    {n : ℕ} {β : IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {β₂ : IntegralSingularHomology 2 (ComplexPoint F.over)}
    (A : PrestableTheory Y n β) (A₂ : PrestableTheory F n β₂)
    (τ : StackInGroupoids.Hom (stableMapDMRealization F n β₂).X (stableMapDMRealization Y n β).X)
    (σ : Equiv.Perm (Fin n))
    (cmp : BigJFixedCurveComparison σ i.left τ (stableMapCurve Y n β) (stableMapCurve F n β₂)
      (fun z => stableMapCurveBase z) (fun z => stableMapCurveBase z)
      (fun z l => (stableMapCurveMark l z).1) (fun z l => (stableMapCurveMark l z).1)
      (fun z => ((stableMapFamily Y n β).obj z).fiber.of.obj.map ≫ pullback.fst _ _)
      (fun z => pullback F.structureMap ((stableMapFamily F n β₂).obj z).base.hom)
      (fun z => ((stableMapFamily F n β₂).obj z).fiber.of.obj.map)
      (fun _ => pullback.fst _ _))
    (τS : Cell((stableMapDMRealization F n β₂).X,schemeStack S;
      τ.vcomp (stableMapDMRealization Y n β).toBase,(stableMapDMRealization F n β₂).toBase)) :
    BigJFixedNocutGeometry i A A₂ τ := by
  obtain ⟨m⟩ := A.exists_curveModel
  obtain ⟨l⟩ := A₂.exists_curveModel
  obtain ⟨a,t,ab,e,ha,ht,ar,point⟩ :=
    bigJFixed_nocut_bases l.toCurveStackModel m.toCurveStackModel σ
  obtain ⟨hs,hi,hh⟩ := bigJFixed_nocut_structure i A A₂ τ τS a t ar e
  have hr : ∀ {z w} (f : z ⟶ w), (stableMapCurve Y n β).map f ≫
      (((stableMapFamily Y n β).obj w).fiber.of.obj.map ≫ pullback.fst _ _) =
      ((stableMapFamily Y n β).obj z).fiber.of.obj.map ≫ pullback.fst _ _ := by
    intro z w f
    rw [← Category.assoc]
    exact (markedMapCurveMap_cartesian ((stableMapFamily Y n β).map f)).2.2
  obtain ⟨c, θ, sq, eρ, hpt, hT⟩ := bigJFixed_nocut_square l.toCurveStackModel m.toCurveStackModel
    σ a t ab e point A.p A₂.p τ ha ht hs i.left A.theory.F A₂.theory.F
    (stableMapCurve Y n β) (stableMapCurve F n β₂)
    (fun z => stableMapCurveBase z) (fun z => stableMapCurveBase z)
    (fun z j => (stableMapCurveMark j z).1) (fun z j => (stableMapCurveMark j z).1)
    m.total l.total m.total_base l.total_base m.total_mark l.total_mark m.total_map l.total_map
    (fun z => ((stableMapFamily Y n β).obj z).fiber.of.obj.map ≫ pullback.fst _ _)
    (fun z => pullback F.structureMap ((stableMapFamily F n β₂).obj z).base.hom)
    (fun z => ((stableMapFamily F n β₂).obj z).fiber.of.obj.map)
    (fun _ => pullback.fst _ _) hr m.value l.value cmp
  apply (bigJFixedNocutGeometry_iff i A A₂ τ).mpr
  dsimp only
  exact ⟨rfl, bigJFixed_nocut_factor _ _ _ _ _ _ _ _ _ _ _ _ _ cmp, θ, a, t,
    sq, c, e, eρ, ha, ht, ar, hpt, hi, hh, hT⟩
end HodgeAtoms.Stack
