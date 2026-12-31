module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.seed_base
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.cartesian_helpers

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "base" => Spec (CommRingCat.of ℂ)
local notation "St" => StackInGroupoids.toSchPseudofunctor
open CategoryTheory.Bicategory

seal stableMapDMRealization in
/-- **The base of the centre in a product.** Let two families of stable maps over `Q`, to `Y` and
to `F`, have their curves identified compatibly with the bases, the maps to the targets and the
marked sections up to a relabelling. If a stack `D'` is a product of a stack `Ab` and the base of
prestable curves of the second family, and the classifying map of the second family factors
through `D'` up to isomorphism, then `D'` is also a product of `Ab` and the base of prestable
curves of the first family, and the classifying map of the first family factors through `D'` up to
isomorphism, by the same map to `D'`. -/
theorem bigJFixed_series_centre_base {Q : StackOver base}
    {Y F : SmoothProjectiveComplexVariety} {k m : ℕ} {δ : H₂(Y)} {β : H₂(F)}
    (i : F.over ⟶ Y.over) (g : StackOver.Hom Q M(Y,k,δ)) (x : StackOver.Hom Q M(F,m,β))
    (P : PrestableTheory Y k δ) (T₂ : PrestableTheory F m β)
    (μ : P.CurveModel) (μ₂ : T₂.CurveModel) (ρ : Fin k ≃ Fin m)
    (u : CoGrothendieck.map g.left ⋙ stableMapCurve Y k δ ≅
      CoGrothendieck.map x.left ⋙ stableMapCurve F m β)
    (hb : ∀ z, u.hom.app z ≫ stableMapCurveBase ((CoGrothendieck.map x.left).obj z) =
      stableMapCurveBase ((CoGrothendieck.map g.left).obj z))
    (ht : ∀ z, u.hom.app z ≫
      ((stableMapFamily F m β).obj ((CoGrothendieck.map x.left).obj z)).fiber.of.obj.map ≫
      pullback.fst _ _ ≫ i.left =
      ((stableMapFamily Y k δ).obj ((CoGrothendieck.map g.left).obj z)).fiber.of.obj.map ≫
        pullback.fst _ _)
    (hm : ∀ z l, (stableMapCurveMark l ((CoGrothendieck.map g.left).obj z)).1 ≫ u.hom.app z =
      (stableMapCurveMark (ρ l) ((CoGrothendieck.map x.left).obj z)).1)
    {D' Ab : StackOver base} (q : StackOver.Hom Q D') (vc : StackOver.Hom D' Ab)
    (uc₂ : StackOver.Hom D' T₂.base)
    (cart : IsTwoCartesian vc.left uc₂.left Ab.toBase T₂.base.toBase)
    (sq : Nonempty (Cell(Q.X,T₂.B;x.left.vcomp T₂.p,q.left.vcomp uc₂.left))) :
    ∃ uc : StackOver.Hom D' P.base,
      IsTwoCartesian vc.left uc.left Ab.toBase P.base.toBase ∧
      Nonempty (Cell(Q.X,P.B;(Pseudofunctor.StrongTrans.id (St Q.X)).vcomp (g.left.vcomp P.p),
        q.left.vcomp uc.left)) := by
  obtain ⟨w, hw, ⟨c⟩⟩ := bigJFixed_seed_base i g x P T₂ μ μ₂ ρ u hb ht hm
  obtain ⟨s⟩ := sq
  refine ⟨@CategoryStruct.comp (Over (schemeStack base)) inferInstance _ _ _ uc₂ w, ?_, ⟨?_⟩⟩
  · exact isTwoCartesian_postcomp_left_of_equiv (e := w.left) cart
      (fun V => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).1 hw V.as.unop) (Over.w w)
  · exact leftUnitor (B := SchPseudofunctor.{0}) (g.left.vcomp P.p) ≪≫ c ≪≫
      whiskerRightIso (B := SchPseudofunctor.{0}) s w.left ≪≫
      associator (B := SchPseudofunctor.{0}) q.left uc₂.left w.left

end HodgeAtoms.Stack
