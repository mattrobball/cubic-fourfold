module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.transported_hodge_spaces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.cochain_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.hodge_class_pullback
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import Other.AlgebraicTopology.Singular.CohomologyZero
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.HomologyZeroNaturality
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Topology.ContinuousMap.LocallyConvex
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
public import Mathlib.Topology.Metrizable.ContinuousMap

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum ContDiff Manifold

namespace HodgeAtoms

/-- Pullback along a compatible isomorphism of smooth connected projective complex varieties
induces linear equivalences on ULift and Betti total complex singular cohomology intertwining
all comparison maps, transporting rational Hodge generators, both Hodge subspaces `A` and `V`,
and the degree-zero unit classes. -/
@[blueprint "ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.hodge_transport"]
theorem hodgeTransport_of_iso
    (Y Y' : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) :
    let eTop : TopCat.of Y.analyticPoint ⟶ TopCat.of Y'.analyticPoint :=
      complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)
    let eULift :
        (⨁ n : ℕ, ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op (TopCat.of Y'.analyticPoint)))) →ₗ[ℂ]
        (⨁ n : ℕ, ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op (TopCat.of Y.analyticPoint)))) :=
      DirectSum.lmap (fun n =>
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ))
          (k := ℂ) (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTop n).hom)
    let eBetti :
        (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) n) →ₗ[ℂ]
        (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :=
      DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n eTop)
    let eTau :
        (⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y'.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) →ₗ[ℂ]
        (⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) :=
      (ordinaryCohomologyPullback ℂ eTop.hom).toLinearMap
    (∃ eU :
        (⨁ n : ℕ, ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op (TopCat.of Y'.analyticPoint)))) ≃ₗ[ℂ]
        (⨁ n : ℕ, ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op (TopCat.of Y.analyticPoint)))),
      eU.toLinearMap = eULift) ∧
    (∃ eB :
        (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) n) ≃ₗ[ℂ]
        (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n),
      eB.toLinearMap = eBetti) ∧
    (∀ x, complexPointULiftToBetti Y.over (eULift x) = eBetti (complexPointULiftToBetti Y'.over x)) ∧
    (∀ x, complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over)) (eBetti x) =
      eTau (complexBettiToTauCeti (TopCat.of (ComplexPoint Y'.over)) x)) ∧
    (∀ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y' p)),
      ∃ (b : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ))
          (k := ℂ) (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTop (2 * p)).hom
            ((complexCoefficients Y'.analyticPoint (2 * p)).1.1 a) =
          (complexCoefficients Y.analyticPoint (2 * p)).1.1 b) ∧
    ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ))
        (k := ℂ) (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTop 0).hom
      ((singularCohomologyULiftEquiv ℂ (TopCat.of Y'.analyticPoint) 0).symm
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y'.analyticPoint))) =
      ((singularCohomologyULiftEquiv ℂ (TopCat.of Y.analyticPoint) 0).symm
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint)))) ∧
    (Singular.cohomologyMap ℂ 0 eTop
      (Singular.cohomologyUnitZero ℂ (TopCat.of (ComplexPoint Y'.over))) =
      Singular.cohomologyUnitZero ℂ (TopCat.of (ComplexPoint Y.over))) ∧
    (Submodule.map eULift (hodgeClassSpaces Y').1.1 = (hodgeClassSpaces Y).1.1 ∧
      Submodule.map eULift (hodgeClassSpaces Y').1.2 = (hodgeClassSpaces Y).1.2) ∧
    (Submodule.map eBetti (transportedHodgeSpaces Y').1 = (transportedHodgeSpaces Y).1 ∧
      Submodule.map eBetti (transportedHodgeSpaces Y').2 = (transportedHodgeSpaces Y).2) := by
  intro eTop eULift eBetti eTau
  have heInv : e.inv ≫ Y.structureMap = Y'.structureMap := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  let eOver : Y.over ⟶ Y'.over := Over.homMk e.hom he
  let eOverInv : Y'.over ⟶ Y.over := Over.homMk e.inv heInv
  let eTopInv : TopCat.of Y'.analyticPoint ⟶ TopCat.of Y.analyticPoint :=
    complexAnalytification.map eOverInv
  have hOver_comp : eOver ≫ eOverInv = 𝟙 Y.over := Over.OverMorphism.ext e.hom_inv_id
  have hOverInv_comp : eOverInv ≫ eOver = 𝟙 Y'.over := Over.OverMorphism.ext e.inv_hom_id
  have heTop_comp : eTop ≫ eTopInv = 𝟙 (TopCat.of Y.analyticPoint) :=
    (complexAnalytification.map_comp eOver eOverInv).symm.trans
      ((congrArg complexAnalytification.map hOver_comp).trans (complexAnalytification.map_id Y.over))
  have heTopInv_comp : eTopInv ≫ eTop = 𝟙 (TopCat.of Y'.analyticPoint) :=
    (complexAnalytification.map_comp eOverInv eOver).symm.trans
      ((congrArg complexAnalytification.map hOverInv_comp).trans (complexAnalytification.map_id Y'.over))
  -- 1. eULift equivalence
  let eULiftInv :
      (⨁ n : ℕ, ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op (TopCat.of Y.analyticPoint)))) →ₗ[ℂ]
      (⨁ n : ℕ, ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op (TopCat.of Y'.analyticPoint)))) :=
    DirectSum.lmap (fun n =>
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ))
        (k := ℂ) (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTopInv n).hom)
  have heULift_left : ∀ x, eULiftInv (eULift x) = x := by
    intro x
    ext n
    change ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n).map eTop.op ≫
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).map eTopInv.op).hom (x n) = x n
    rw [← CategoryTheory.Functor.map_comp, ← op_comp, heTopInv_comp, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  have heULift_right : ∀ x, eULift (eULiftInv x) = x := by
    intro x
    ext n
    change ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n).map eTopInv.op ≫
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).map eTop.op).hom (x n) = x n
    rw [← CategoryTheory.Functor.map_comp, ← op_comp, heTop_comp, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  let eU :
      (⨁ n : ℕ, ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op (TopCat.of Y'.analyticPoint)))) ≃ₗ[ℂ]
      (⨁ n : ℕ, ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op (TopCat.of Y.analyticPoint)))) :=
    { toFun := eULift
      invFun := eULiftInv
      left_inv := heULift_left
      right_inv := heULift_right
      map_add' := eULift.map_add
      map_smul' := eULift.map_smul }
  -- 2. eBetti equivalence
  let eBettiInv :
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) →ₗ[ℂ]
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) n) :=
    DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n eTopInv)
  have heBetti_left : ∀ x, eBettiInv (eBetti x) = x := by
    intro x
    ext n
    change (Singular.cohomologyMap ℂ n eTopInv).comp (Singular.cohomologyMap ℂ n eTop) (x n) = x n
    rw [← Singular.cohomologyMap_comp, heTopInv_comp, Singular.cohomologyMap_id]
    rfl
  have heBetti_right : ∀ x, eBetti (eBettiInv x) = x := by
    intro x
    ext n
    change (Singular.cohomologyMap ℂ n eTop).comp (Singular.cohomologyMap ℂ n eTopInv) (x n) = x n
    rw [← Singular.cohomologyMap_comp, heTop_comp, Singular.cohomologyMap_id]
    rfl
  let eB :
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y'.over)) n) ≃ₗ[ℂ]
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :=
    { toFun := eBetti
      invFun := eBettiInv
      left_inv := heBetti_left
      right_inv := heBetti_right
      map_add' := eBetti.map_add
      map_smul' := eBetti.map_smul }
  -- 3. Naturality of comparison maps
  obtain ⟨_, hULiftHomInvNat, hActualULiftNat, _⟩ :=
    singularCochainULift_and_coeffChange_naturality Y Y' e he
  have hBettiCmpNat : ∀ (n : ℕ) (x : _),
      complexBettiCompare (TopCat.of (ComplexPoint Y.over)) n
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) eTop n).hom x) =
      Singular.cohomologyMap ℂ n eTop
        (complexBettiCompare (TopCat.of (ComplexPoint Y'.over)) n x) := by
    intro n x
    rw [complexBettiCompare_eq_choose, complexBettiCompare_eq_choose]
    exact (LinearMap.congr_fun (((Classical.choose_spec (betti_hc_cochain_comparison ℂ)).2.2.2.2 n).1 eTop) x).symm
  have hULiftToBetti : ∀ x,
      complexPointULiftToBetti Y.over (eULift x) = eBetti (complexPointULiftToBetti Y'.over x) := by
    intro x
    ext n
    have hx : (eULift x) n = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ))
        (k := ℂ) (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTop n).hom (x n) :=
      DirectSum.lmap_apply _ x n
    change (complexBettiCompare (TopCat.of (ComplexPoint Y.over)) n)
        ((actualComplexPointSingularCohomologyULiftIso Y.over ℂ n).hom.hom ((eULift x) n)) =
      Singular.cohomologyMap ℂ n eTop
        ((complexBettiCompare (TopCat.of (ComplexPoint Y'.over)) n)
          ((actualComplexPointSingularCohomologyULiftIso Y'.over ℂ n).hom.hom (x n)))
    rw [hx, hActualULiftNat n (x n)]
    exact hBettiCmpNat n _
  have hBettiToTau : ∀ x,
      complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over)) (eBetti x) =
        eTau (complexBettiToTauCeti (TopCat.of (ComplexPoint Y'.over)) x) := by
    intro x
    ext n
    simp only [complexBettiToTauCeti, eBetti, eTau, ordinaryCohomologyPullback_toLinearMap ℂ eTop,
      DirectSum.coe_congrLinearEquiv, DirectSum.lmap_apply, LinearEquiv.coe_toLinearMap]
    apply (complexBettiCompare (TopCat.of (ComplexPoint Y.over)) n).injective
    rw [LinearEquiv.apply_symm_apply, hBettiCmpNat n, LinearEquiv.apply_symm_apply]
  -- 4. Hodge component and rational Hodge class transport in both directions
  obtain ⟨hCompULift_fwd, hHdg_fwd⟩ := hodgeClassPullback_of_iso Y Y' e he
  obtain ⟨hCompULift_bwd, hHdg_bwd⟩ := hodgeClassPullback_of_iso Y' Y e.symm heInv
  -- 5. Unit preservation
  have hUnitULift : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ))
      (k := ℂ) (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTop 0).hom
      ((singularCohomologyULiftEquiv ℂ (TopCat.of Y'.analyticPoint) 0).symm
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y'.analyticPoint))) =
      ((singularCohomologyULiftEquiv ℂ (TopCat.of Y.analyticPoint) 0).symm
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))) := by
    change (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ))
        (k := ℂ) (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTop 0).hom
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
          (singularCochainULiftIso ℂ (TopCat.of Y'.analyticPoint)).1).inv.hom
            (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y'.analyticPoint))) =
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
          (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
            (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint)))
    rw [hULiftHomInvNat ℂ eTop 0, TauCeti.singularCohomologyMap_singularCohomologyZeroOne eTop]
  have hUnitBetti : Singular.cohomologyMap ℂ 0 eTop
      (Singular.cohomologyUnitZero ℂ (TopCat.of (ComplexPoint Y'.over))) =
      Singular.cohomologyUnitZero ℂ (TopCat.of (ComplexPoint Y.over)) := by
    apply (Singular.cohomologyEquivDualHomology ℂ (TopCat.of (ComplexPoint Y.over)) 0).injective
    apply LinearMap.ext
    intro z
    rw [Singular.cohomologyEquivDualHomology_cohomologyMap,
      Singular.cohomologyEquivDualHomology_cohomologyUnitZero,
      Singular.cohomologyEquivDualHomology_cohomologyUnitZero]
    exact (ConcreteCategory.congr_hom (TopCat.singularHomology₀ε_naturality eTop (ModuleCat.of ℂ ℂ)) z)
  -- 6. hodgeClassSpaces and transportedHodgeSpaces preservation
  have hlof : ∀ (k : ℕ) (v : ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op (TopCat.of Y'.analyticPoint)))),
      eULift (DirectSum.of (fun i => ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) i).obj (Opposite.op (TopCat.of Y'.analyticPoint)))) k v) =
      DirectSum.of (fun i => ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) i).obj (Opposite.op (TopCat.of Y.analyticPoint)))) k
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
          (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTop k).hom v) :=
    fun k v => DirectSum.lmap_of (fun n => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ))
      (k := ℂ) (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTop n).hom) k v
  have hlofInv : ∀ (k : ℕ) (v : ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op (TopCat.of Y.analyticPoint)))),
      eULiftInv (DirectSum.of (fun i => ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) i).obj (Opposite.op (TopCat.of Y.analyticPoint)))) k v) =
      DirectSum.of (fun i => ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) i).obj (Opposite.op (TopCat.of Y'.analyticPoint)))) k
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
          (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTopInv k).hom v) :=
    fun k v => DirectSum.lmap_of (fun n => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ))
      (k := ℂ) (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTopInv n).hom) k v
  have hSpaces1 : Submodule.map eULift (hodgeClassSpaces Y').1.1 = (hodgeClassSpaces Y).1.1 := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, (hodgeClassSpaces Y').2.1]
      refine iSup_le fun p => ?_
      rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_comap]
      obtain ⟨b, hb⟩ := hHdg_fwd p a
      have hEq := (hlof (2 * p) ((complexCoefficients Y'.analyticPoint (2 * p)).1.1 a)).trans
        (congrArg (DirectSum.of (fun i => ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) i).obj (Opposite.op (TopCat.of Y.analyticPoint)))) (2 * p)) hb)
      have hmem : DirectSum.of (fun i => ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
            (ModuleCat.of ℂ (ULift.{0} ℂ)) i).obj (Opposite.op (TopCat.of Y.analyticPoint)))) (2 * p)
            ((complexCoefficients Y.analyticPoint (2 * p)).1.1 b) ∈ (hodgeClassSpaces Y).1.1 := by
        rw [(hodgeClassSpaces Y).2.1]
        exact Submodule.mem_iSup_of_mem p (Submodule.mem_map_of_mem (Submodule.subset_span ⟨b, rfl⟩))
      rw [← hEq] at hmem
      exact hmem
    · intro y hy
      refine ⟨eULiftInv y, ?_, heULift_right y⟩
      have hle : (hodgeClassSpaces Y).1.1 ≤ Submodule.comap eULiftInv (hodgeClassSpaces Y').1.1 := by
        rw [(hodgeClassSpaces Y).2.1]
        refine iSup_le fun p => ?_
        rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
        rintro _ ⟨b, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_comap]
        obtain ⟨a, ha⟩ := hHdg_bwd p b
        have hEq := (hlofInv (2 * p) ((complexCoefficients Y.analyticPoint (2 * p)).1.1 b)).trans
          (congrArg (DirectSum.of (fun i => ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
            (ModuleCat.of ℂ (ULift.{0} ℂ)) i).obj (Opposite.op (TopCat.of Y'.analyticPoint)))) (2 * p)) ha)
        have hmem : DirectSum.of (fun i => ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
              (ModuleCat.of ℂ (ULift.{0} ℂ)) i).obj (Opposite.op (TopCat.of Y'.analyticPoint)))) (2 * p)
              ((complexCoefficients Y'.analyticPoint (2 * p)).1.1 a) ∈ (hodgeClassSpaces Y').1.1 := by
          rw [(hodgeClassSpaces Y').2.1]
          exact Submodule.mem_iSup_of_mem p (Submodule.mem_map_of_mem (Submodule.subset_span ⟨a, rfl⟩))
        rw [← hEq] at hmem
        exact hmem
      exact hle hy
  have hSpaces2 : Submodule.map eULift (hodgeClassSpaces Y').1.2 = (hodgeClassSpaces Y).1.2 := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, (hodgeClassSpaces Y').2.2.2.2.2.2]
      refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [Submodule.mem_comap]
      have hEq := hlof (p + q) y
      have hmem : DirectSum.of (fun i => ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
            (ModuleCat.of ℂ (ULift.{0} ℂ)) i).obj (Opposite.op (TopCat.of Y.analyticPoint)))) (p + q)
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
              (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTop (p + q)).hom y) ∈ (hodgeClassSpaces Y).1.2 := by
        rw [(hodgeClassSpaces Y).2.2.2.2.2.2]
        exact Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem q
          (Submodule.mem_iSup_of_mem hpq (Submodule.mem_map_of_mem (hCompULift_fwd p q y hy))))
      rw [← hEq] at hmem
      exact hmem
    · intro y hy
      refine ⟨eULiftInv y, ?_, heULift_right y⟩
      have hle : (hodgeClassSpaces Y).1.2 ≤ Submodule.comap eULiftInv (hodgeClassSpaces Y').1.2 := by
        rw [(hodgeClassSpaces Y).2.2.2.2.2.2]
        refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ?_
        rintro _ ⟨z, hz, rfl⟩
        rw [Submodule.mem_comap]
        have hEq := hlofInv (p + q) z
        have hmem : DirectSum.of (fun i => ↑((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
              (ModuleCat.of ℂ (ULift.{0} ℂ)) i).obj (Opposite.op (TopCat.of Y'.analyticPoint)))) (p + q)
              ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ (ULift.{0} ℂ)) (k := ℂ)
                (M := ModuleCat.of ℂ (ULift.{0} ℂ)) eTopInv (p + q)).hom z) ∈ (hodgeClassSpaces Y').1.2 := by
          rw [(hodgeClassSpaces Y').2.2.2.2.2.2]
          exact Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem q
            (Submodule.mem_iSup_of_mem hpq (Submodule.mem_map_of_mem (hCompULift_bwd p q z hz))))
        rw [← hEq] at hmem
        exact hmem
      exact hle hy
  have hTrans1 : Submodule.map eBetti (transportedHodgeSpaces Y').1 = (transportedHodgeSpaces Y).1 := by
    unfold transportedHodgeSpaces
    rw [← Submodule.map_comp, ← hSpaces1, ← Submodule.map_comp]
    congr 1
    apply LinearMap.ext
    intro x
    exact (hULiftToBetti x).symm
  have hTrans2 : Submodule.map eBetti (transportedHodgeSpaces Y').2 = (transportedHodgeSpaces Y).2 := by
    unfold transportedHodgeSpaces
    rw [← Submodule.map_comp, ← hSpaces2, ← Submodule.map_comp]
    congr 1
    apply LinearMap.ext
    intro x
    exact (hULiftToBetti x).symm
  exact ⟨⟨eU, rfl⟩, ⟨eB, rfl⟩, hULiftToBetti, hBettiToTau, hHdg_fwd, hUnitULift, hUnitBetti,
    ⟨hSpaces1, hSpaces2⟩, ⟨hTrans1, hTrans2⟩⟩

end HodgeAtoms
