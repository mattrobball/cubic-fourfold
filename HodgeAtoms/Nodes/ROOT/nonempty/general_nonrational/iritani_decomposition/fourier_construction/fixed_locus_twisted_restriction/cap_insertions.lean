module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.insertion_push
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
public section
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped TensorProduct Classical
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2

local notation "Lloc" => Localization (equivariantChowDenominators.{0} 1)
local notation "Laur" => LaurentPolynomial ℂ

local notation "PB(" a ")" => (ordinaryCohomologyPullback ℂ (complexAlgebraicSpaceRealization.map a).hom).toRingHom

/-- Evaluate the same ordered polynomial insertions through either proper map
out of a component, using the evaluation squares on coarse spaces. -/
theorem bigJFixed_cap_insertions
    (F : FppfSliceStack SpecC) (hF : IsSeparatedDMFiniteType (Base(F)))
    (G : FppfSliceStack SpecC) (hg : IsSeparatedDMFiniteType (Base(G)))
    {d : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T) G G
      (trivialCoherentAction (yonedaGrp.obj T) G.val) (𝟙 _) d)
    (Q₀ : FppfSliceStack SpecC) (hQ : IsSeparatedDMFiniteType (Base(Q₀)))
    {dQ : _} (hdQ : IsTorsorQuotientCoconeEvaluation (𝟙 T) Q₀ Q₀
      (trivialCoherentAction (yonedaGrp.obj T) Q₀.val) (𝟙 _) dQ)
    {dF : _} (hdF : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
      (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) dF) :
    let X := trivialEquivariantDMStack G hg 1
    let Z := trivialEquivariantDMStack F hF 1
    let q := (trivialActionQuotientProjection T G d hd).left
    let π := (trivialActionQuotientProjection T F dF hdF).left
    let Q := trivialEquivariantDMStack Q₀ hQ 1
    let πq := (trivialActionQuotientProjection T Q₀ dQ hdQ).left
    ∀ (f : X.action.action ⟶ Z.action.action) (g : StackOver.Hom (Base(G)) (Base(F))),
    @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp g.left)
      ((equivariantQuotientMap X Z f).vcomp π) →
    ∀ (hf : IsProperMorphismDMStacks X.isDM Z.isDM
        (coherentActionUnderlyingMap T X.stack X.action Z.stack Z.action f))
      (_proper : IsProperMorphismDMStacks hg hF g),
    ∀ (inc₀ : X.action.action ⟶ Q.action.action) (inc : StackOver.Hom (Base(G)) (Base(Q₀))),
    @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp inc.left)
      ((equivariantQuotientMap X Q inc₀).vcomp πq) →
    ∀ (hi : IsProperMorphismDMStacks X.isDM Q.isDM
        (coherentActionUnderlyingMap T X.stack X.action Q.stack Q.action inc₀))
      (_properInc : IsProperMorphismDMStacks hg hQ inc)
    (_pG : dmFiniteTypeProperStacks.IsProperStack (Base(G))) (pF : dmFiniteTypeProperStacks.IsProperStack (Base(F)))
    (pQ : dmFiniteTypeProperStacks.IsProperStack (Base(Q₀)))
    {A B C : Over (AlgSpace.ofScheme.obj SpecC)} (πG : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace A))
    (_hcG : coarseModuliSpaceDMStack (Base(G)) hg.1 hg.2.1 hg.2.2 A.left πG.left)
    (πF : StackOver.Hom (Base(F)) (StackOver.ofAlgSpace B))
    (hcF : coarseModuliSpaceDMStack (Base(F)) hF.1 hF.2.1 hF.2.2 B.left πF.left)
    (coarseMap : A ⟶ B) (_hcoarseMap : Nonempty (Pseudofunctor.StrongTrans.Modification
      (πG.left.vcomp (HodgeAtoms.Stack.ofPresheafHom coarseMap.left.hom)) (g.left.vcomp πF.left)))
    (πQ : StackOver.Hom (Base(Q₀)) (StackOver.ofAlgSpace C))
    (hcQ : coarseModuliSpaceDMStack (Base(Q₀)) hQ.1 hQ.2.1 hQ.2.2 C.left πQ.left)
    (coarseInc : A ⟶ C) (_hcoarseInc : Nonempty (Pseudofunctor.StrongTrans.Modification
      (πG.left.vcomp (HodgeAtoms.Stack.ofPresheafHom coarseInc.left.hom)) (inc.left.vcomp πQ.left)))
    (coeff : Lloc →+* Laur)
    {n : ℕ} (Y : Fin n → Over (AlgSpace.ofScheme.obj SpecC))
    (evF : ∀ i, B ⟶ Y i) (evQ : ∀ i, C ⟶ Y i)
    (_sq : ∀ i, coarseMap ≫ evF i = coarseInc ≫ evQ i)
    (word : ∀ i, Polynomial (OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj (Y i)) ℂ)),
    let p := (List.ofFn fun i => (word i).map PB(evF i)).prod
    let pQw := (List.ofFn fun i => (word i).map PB(evQ i)).prod
    ∀ x : LocalizedEquivariantChow X,
    bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj B)
      (localizedTrivialActionBettiCycleClass 1 F hF pF πF hcF coeff
        (localizedEquivariantChowPushforward X Z f hf x)) p =
    bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj C)
      (localizedTrivialActionBettiCycleClass 1 Q₀ hQ pQ πQ hcQ coeff
        (localizedEquivariantChowPushforward X Q inc₀ hi x)) pQw := by
  intro X Z q π Q πq f g cell hf proper inc₀ inc cellQ hi properInc pG pF pQ A B C πG hcG πF hcF
    coarseMap hcoarseMap πQ hcQ coarseInc hcoarseInc coeff n Y evF evQ sq word p pQw x
  rw [bigJFixed_insertion_push F hF G hg hd hdF f g cell hf proper pG pF πG hcG πF hcF
        coarseMap hcoarseMap coeff p x,
      bigJFixed_insertion_push Q₀ hQ G hg hd hdQ inc₀ inc cellQ hi properInc pG pQ πG hcG πQ hcQ
        coarseInc hcoarseInc coeff pQw x]
  apply congrArg
  change Polynomial.mapRingHom PB(coarseMap) _ = Polynomial.mapRingHom PB(coarseInc) _
  unfold p pQw
  rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  change ((word i).map PB(evF i)).map PB(coarseMap) = ((word i).map PB(evQ i)).map PB(coarseInc)
  rw [Polynomial.map_map, Polynomial.map_map]
  suffices h : PB(coarseMap).comp PB(evF i) = PB(coarseInc).comp PB(evQ i) by rw [h]
  apply RingHom.ext
  intro t
  have h := congrArg (fun a => PB(a) t) (sq i)
  simp only [Functor.map_comp] at h
  exact (ordinaryCohomologyPullback_comp _ _ t).symm.trans
    (h.trans (ordinaryCohomologyPullback_comp _ _ t))

end HodgeAtoms
