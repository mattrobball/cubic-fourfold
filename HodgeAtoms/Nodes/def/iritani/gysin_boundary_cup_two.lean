module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.VectorBundle.Thom.Gysin
import TauCeti.AlgebraicTopology.Cohomology.Cup.Connecting
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp

public section

open CategoryTheory MonoidalCategory Bundle TauCeti

namespace HodgeAtoms

universe w

/-- The Gysin connecting map intertwines left cup product by a degree-two
class with left cup product by its pullback to the punctured bundle. -/
theorem gysinBoundary_cup_two {B : Type w} [TopologicalSpace B] (F : Type*)
    [TopologicalSpace F] (E : B → Type w) [TopologicalSpace (TotalSpace F E)]
    [∀ b, Zero (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    {K : Type w} [CommRing K] (M : ModuleCat.{w} K)
    {n q l m r t v : ℕ} (hl : l + 1 = m) (h : q + n = m)
    (ht : t + 1 = v) (hr : r + n = v) (hql : 2 + l = t) (hqr : 2 + q = r)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (hu : Function.Bijective (thomMap F E M n q m h u))
    (hu' : Function.Bijective (thomMap F E M n r v hr u))
    (a : (TopCat.of B).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 2)
    (y : (thomPair F E).snd.singularCohomology (ModuleCat.of K K) K M l) :
    gysinδ F E M ht hr u hu'
        ((thomPair F E).snd.singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (λ_ M).hom
          2 l t hql (TopCat.singularCohomologyMap (zeroSectionComplProjHom F E) 2 a) y) =
      (TopCat.of B).singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (λ_ M).hom
        2 q r hqr a (gysinδ F E M hl h u hu y) := by
  have hv : 2 + m = v := by omega
  apply (gysinδ_eq_iff F E M ht hr u hu' _ _).mpr
  rw [thomMap_singularCup F E h hqr hr hv u a, thomMap_gysinδ,
    zeroSectionComplProjHom_def, TopCat.singularCohomologyMap_comp_apply]
  have hδ := TopPair.singularCohomologyδ_singularCup K (thomPair F E)
    (λ_ (𝟙_ (ModuleCat.{w} K))).inv (λ_ M).hom hql hl ht hv
    (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) (thomPairProj F E) 2 a) y
  rw [neg_one_sq, one_smul] at hδ
  exact hδ.symm

end HodgeAtoms
