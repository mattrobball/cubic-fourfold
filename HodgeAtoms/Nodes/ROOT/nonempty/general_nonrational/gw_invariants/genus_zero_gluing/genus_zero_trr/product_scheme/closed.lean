module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import StacksFrontier.AlgebraicGeometry.Chow.ExteriorProductCapCommutingEveryCap
public import StacksFrontier.AlgebraicGeometry.Chow.VoevodskyNilpotence.RationalPointExteriorProduct
import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge.api
import HodgeAtoms.Nodes.«def».chow.cycle_eq_sum_single
import StacksFrontier.AlgebraicGeometry.Chow.ExteriorProductFundamentalClassBivariant
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Chow
open HodgeAtoms.Chow.StacksHomotopyBridge
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- The exterior product with the class of an integral closed subscheme is flat pullback to
the product with that subscheme followed by proper pushforward. -/
theorem trrProduct_closed (k : Type u) [Field k] {X Y V : Scheme.{u}}
    (sX : X ⟶ (fieldChowSituation k).S) [LocallyOfFiniteType sX]
    (sY : Y ⟶ (fieldChowSituation k).S) [LocallyOfFiniteType sY]
    (i : V ⟶ X) [IsClosedImmersion i] [AlgebraicGeometry.IsIntegral V] (d : ℕ)
    (hd : relativeDimension (fieldChowSituation k).dimensionFunction (i ≫ sX) (genericPoint V) = d)
    (hrel : Stacks.AlgebraicGeometry.RelativeDimension (pullback.snd (i ≫ sX) sY) d)
    (b : ℤ) (c : chowGroup (fieldChowSituation k) sY b) :
    chowExteriorProduct (fieldChowSituation k) (fieldChowSituation_dimensionFunction_of_isClosed k) sX sY d b
      (properChowPushforward (fieldChowSituation k) (i ≫ sX) sX i rfl d
        (properPushforwardDescends _ _ _ _ _ _)
        (fundamentalChowClass (fieldChowSituation k) (i ≫ sX) d) ⊗ₜ[ℤ] c) =
    properChowPushforward (fieldChowSituation k) (pullback.fst (i ≫ sX) sY ≫ i ≫ sX)
      (pullback.fst sX sY ≫ sX) (exteriorProductFstMap sX sY (i ≫ sX) i rfl)
      (exteriorProductFstMap_comp_structureMorphism sX sY (i ≫ sX) i rfl) (d + b)
      (properPushforwardDescends _ _ _ _ _ _)
      (chowGroupDegreeEquiv (fieldChowSituation k) (pullback.fst (i ≫ sX) sY ≫ i ≫ sX)
        (add_comm b (d : ℤ))
        (flatPullbackChowOfRelativeDimension (fieldChowSituation k)
          (pullback.fst (i ≫ sX) sY ≫ i ≫ sX) sY (pullback.snd (i ≫ sX) sY)
          pullback.condition.symm d hrel b c)) := by
  have hi : relativeDimension (fieldChowSituation k).dimensionFunction sX
      (i.base (genericPoint V)) = d := by
    rw [← hd]; exact (relativeDimension_comp_closedImmersion _ i sX (genericPoint V)).symm
  have h₁ := cycleAssociatedToClosedSubscheme_eq_single (fieldChowSituation k) sX i d hi
  have h₂ := fundamentalCycle_eq_single (fieldChowSituation k) (i ≫ sX)
    genericPoints_eq_singleton hd (Field.toIsField _)
  have key := chowGroupDegreeEquiv_flatPullbackChowSnd_eq_chowExteriorProduct
    (fieldChowSituation k) (fieldChowSituation_dimensionFunction_of_isClosed k) (i ≫ sX) sY d hrel hd b
    (flatPullbackFactorsThroughRationalEquivalence_general _ _ _ _ _ _ _ _) c
  unfold flatPullbackChowOfRelativeDimension
  rw [key, fundamentalChowClass, properChowPushforward_mk,
    properPushforward_fundamentalCycle_of_isClosedImmersion]
  refine chowExteriorProduct_mk_eq_properChowPushforward (fieldChowSituation k) (fieldChowSituation_dimensionFunction_of_isClosed k)
    sX (i ≫ sX) i rfl d
    (fun sT _ j z => (exteriorProductWeight_fstMap_of_isClosedImmersion (fieldChowSituation k)
      sX sT (i ≫ sX) i rfl j _ _ z).symm)
    (cycleAssociatedToClosedSubscheme (fieldChowSituation k) sX i d)
    (fundamentalCycle (fieldChowSituation k) (i ≫ sX) d)
    (fun _ => genericPoint V) ?_ ?_ ?_ sY b c
  · rintro ⟨x, hx⟩
    rw [h₁] at hx
    by_contra hne
    exact hx (by
      classical
      rw [Function.locallyFinsuppWithin.single_apply, ite_eq_right (fun h => hne h.symm)])
  · rintro ⟨x, hx⟩
    rw [h₁] at hx
    have hxe : x = i.base (genericPoint V) := by
      by_contra hne
      exact hx (by classical rw [Function.locallyFinsuppWithin.single_apply, ite_eq_right hne])
    subst hxe
    refine (DFunLike.congr_fun h₂ (genericPoint V)).trans
      (Eq.trans ?_ (DFunLike.congr_fun h₁ (i.base (genericPoint V))).symm)
    classical
    simp [Function.locallyFinsuppWithin.single_apply]
  · intro x hx
    have hxe : x = genericPoint V := by
      by_contra hne
      exact hx (by rw [h₂]; classical rw [Function.locallyFinsuppWithin.single_apply, ite_eq_right hne])
    refine ⟨⟨i.base (genericPoint V), ?_⟩, hxe⟩
    rw [Function.mem_support, h₁]
    classical
    simp [Function.locallyFinsuppWithin.single_apply]

/-- On a quasi-compact scheme over a field, homomorphisms out of a Chow group agree when they
agree on the classes of all integral closed subschemes. -/
theorem trrChow_ext (k : Type u) [Field k] {X : Scheme.{u}} [CompactSpace X]
    [IsLocallyNoetherian X] (sX : X ⟶ (fieldChowSituation k).S) [LocallyOfFiniteType sX]
    (n : ℤ) {M : Type*} [AddCommGroup M] (f g : chowGroup (fieldChowSituation k) sX n →+ M)
    (h : ∀ (V : Scheme.{u}) (i : V ⟶ X) [IsClosedImmersion i] [AlgebraicGeometry.IsIntegral V]
      (d : ℕ), (d : ℤ) = n → topologicalKrullDim V = d →
      f (properChowPushforward (fieldChowSituation k) (i ≫ sX) sX i rfl n
        (properPushforwardDescends _ _ _ _ _ _)
        (fundamentalChowClass (fieldChowSituation k) (i ≫ sX) n)) =
      g (properChowPushforward (fieldChowSituation k) (i ≫ sX) sX i rfl n
        (properPushforwardDescends _ _ _ _ _ _)
        (fundamentalChowClass (fieldChowSituation k) (i ≫ sX) n))) : f = g := by
  classical
  have gen (x : X) (hx : x ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension X n) :
      f (tauCeti_chowEquiv sX n (TauCeti.AlgebraicGeometry.Chow.cycleClass
        ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩)) =
      g (tauCeti_chowEquiv sX n (TauCeti.AlgebraicGeometry.Chow.cycleClass
        ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩)) := by
    have hmem : Function.locallyFinsuppWithin.single x (1 : ℤ) ∈
        Stacks.Chow.cyclesOfDimension (fieldChowSituation k) sX n :=
      tauCeti_cycles_eq sX n ▸ HodgeAtoms.Chow.single_mem_cyclesOfDimension hx
    have hk : relativeDimension (fieldChowSituation k).dimensionFunction sX x = n :=
      (mem_cyclesOfDimension_iff_forall_point _ _ _ _).mp hmem _ (by simp)
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le
      (hk ▸ relativeDimension_fieldChowSituation_nonneg k sX x)
    have := isIntegral_integralComponentAt x
    have hp : (integralComponentAt x).subschemeι.base
        (genericPoint (integralComponentAt x).subscheme) = x :=
      genericPointOf_integralComponentAt x
    have e := h _ (integralComponentAt x).subschemeι d hd.symm
      (Stacks.AlgebraicGeometry.topologicalKrullDim_integralComponentAt k sX x (hk.trans hd))
    rw [fundamentalChowClass, properChowPushforward_mk,
      properPushforward_fundamentalCycle_of_isClosedImmersion] at e
    rw [tauCeti_chowEquiv_mk]
    convert e using 3 <;>
    · apply Subtype.ext
      refine Eq.trans ?_ (cycleAssociatedToClosedSubscheme_eq_single (fieldChowSituation k) sX
        (integralComponentAt x).subschemeι n (by rw [hp]; exact hk)).symm
      rw [hp]
      rfl
  have tot : f.comp (tauCeti_chowEquiv sX n).toAddMonoidHom =
      g.comp (tauCeti_chowEquiv sX n).toAddMonoidHom := by
    refine AddMonoidHom.ext fun z => ?_
    obtain ⟨γ, rfl⟩ := TauCeti.AlgebraicGeometry.Chow.cycleClass_surjective z
    obtain ⟨s, hs, e⟩ := HodgeAtoms.Chow.cyclesOfDimension_eq_sum_single γ
    rw [e, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_zsmul, map_zsmul, map_zsmul]
    exact congrArg _ (gen x.1 (hs x.1 x.2))
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨w, rfl⟩ := (tauCeti_chowEquiv sX n).surjective z
  exact DFunLike.congr_fun tot w

end HodgeAtoms
