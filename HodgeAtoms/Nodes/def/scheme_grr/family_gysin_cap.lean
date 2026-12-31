module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
import HodgeAtoms.Nodes.«def».scheme_grr.operations.api
public import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.RegularImmersionSelfIntersection
public import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.CompletedConstantRank
public import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.CompletedRestrictionOfComposite
public import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.GysinChernCharacter
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.ChernPolynomial
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.BoundedComplexChernClass
public import StacksFrontier.AlgebraicGeometry.RegularImmersion.CodimLocal
public import StacksFrontier.AlgebraicGeometry.Chow.SubbundleTopChern.RankOne

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry Stacks.AlgebraicGeometry.RegularIdealSheaf
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- The degree `r` component of the LCI Gysin map of a regular closed immersion of codimension
`r` is its regular normal Gysin class. -/
theorem lciGysinMapComponent_eq_regularNormalGysinClass (C : ChowSituation.{u})
    {Z X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]
    (i : Z ⟶ X) [IsClosedImmersion i] {r : ℕ}
    (hreg : IsRegularClosedImmersionOfCodim i r)
    (hlci : IsLocalCompleteIntersectionMorphism i) (h : GysinMapExists i) :
    lciGysinMapComponent C (i ≫ sX) sX rfl hlci h (r : ℤ) =
      regularNormalGysinClass C (i ≫ sX) sX i rfl hreg := by
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (i ≫ sX)
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI := IsRegularClosedImmersionOfCodim.isFiniteLocallyFreeOfRank_conormalModule i hreg
  haveI : SheafOfModules.IsFiniteLocallyFreeOfRank
      (VirtualNormalBundle.ofIsRegularImmersion i
        (IsRegularClosedImmersionOfCodim.isRegularImmersion i hreg)).bundle r :=
    isFiniteLocallyFreeOfRank_dualSheaf' (conormalModule i) r
  show completedBivariantSequenceOfInvertible C (i ≫ sX) sX i rfl
      (lciGysinMap C (i ≫ sX) sX rfl hlci h) (r : ℤ) = _
  rw [lciGysinMap_eq_completedVirtualNormalGysinClass C sX i
      (IsRegularClosedImmersionOfCodim.isRegularImmersion i hreg) hlci h,
    completedVirtualNormalGysinClass_eq_toCompleted C (i ≫ sX) sX i rfl _ r,
    completedBivariantSequenceOfInvertible_toCompleted_self]
  rfl

/-- The regular Gysin map of a regular closed immersion is the degree `r` component of its
LCI Gysin map on rational Chow groups. -/
theorem regularGysin_eq_lciGysinRationalComponent (C : ChowSituation.{u})
    {Z X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]
    (i : Z ⟶ X) [IsClosedImmersion i] {r : ℕ}
    (hreg : IsRegularClosedImmersionOfCodim i r)
    (hlci : IsLocalCompleteIntersectionMorphism i) (h : GysinMapExists i) :
    regularGysin C sX i hreg =
      lciGysinRationalComponent C (i ≫ sX) sX rfl hlci h (r : ℤ) := by
  refine LinearMap.ext fun β => ?_
  induction β using DirectSum.induction_on with
  | zero => simp
  | of n t =>
    induction t using TensorProduct.inductionOn with
    | tmul a α =>
      rw [regularGysin_of_tmul]
      show _ = rationalChowMap C (i ≫ sX) sX (· - (r : ℤ))
        (lciGysinChow C (i ≫ sX) sX rfl hlci h (r : ℤ)) (DirectSum.of _ n (a ⊗ₜ α))
      rw [rationalChowMap_of_tmul]
      show _ = DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup C (i ≫ sX) j) (n - (r : ℤ)) (a ⊗ₜ
        ((lciGysinMapComponent C (i ≫ sX) sX rfl hlci h (r : ℤ)).capTargetHom
          C (gysinSystemOfInvertible C) (i ≫ sX) sX i rfl (r : ℤ) n α))
      rw [lciGysinMapComponent_eq_regularNormalGysinClass C sX i hreg hlci h]
    | add x y hx hy => simp [map_add, hx, hy]
  | add x y hx hy => simp [map_add, hx, hy]

/-- A Chern polynomial class at constant rank depends only on the isomorphism class of the
module. -/
theorem chernPolynomialClassOfRank_congr_of_iso (C : ChowSituation.{u})
    {X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]
    {E E' : X.Modules} {s : ℕ}
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E s]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E' s]
    (e : E ≅ E') (P : AlgebraicGeometry.ChernPolynomial) :
    chernPolynomialClassOfRank C sX E s P =
      chernPolynomialClassOfRank C sX E' s P := by
  rw [chernPolynomialClassOfRank, chernPolynomialClassOfRank]
  refine commEval_congr _ _ (fun o => ?_) P
  rcases o with _ | i
  · rfl
  · change TotalChowClass.homComponent i (totalChern C sX E s) =
      TotalChowClass.homComponent i (totalChern C sX E' s)
    rw [totalChern_congr C sX e rfl]

/-- Restriction along `i` of the degree `v` component of `chernEval` at `E` is the degree `v`
component of `chernEval` at the pullback of `E`. -/
theorem chowCohomologyRestrictionOfEq_baseChange_chernEval (C : ChowSituation.{u})
    {Z X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]
    (i : Z ⟶ X) [LocallyOfFiniteType i]
    (E : X.Modules) [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]
    {s : ℕ}
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback i).obj E) s]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback i).obj E)]
    {rP : ℕ} (P : MvPolynomial (Fin rP) ℚ) (v : ℕ) :
    ((chowCohomologyRestrictionOfEq C (i ≫ sX) sX rfl (gysinSystemOfInvertible C)
        (gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C) (v : ℤ)).toIntLinearMap.baseChange
      ℚ) (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
        (TotalChowClass.componentAddHom C sX v).toIntLinearMap (chernEval C sX E P)) =
      TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
        (TotalChowClass.componentAddHom C (i ≫ sX) v).toIntLinearMap
        (chernEval C (i ≫ sX) ((Scheme.Modules.pullback i).obj E) P) := by
  simp only [chernEval_eq, map_sum, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  show chowCohomologyRestrictionOfEq C (i ≫ sX) sX rfl (gysinSystemOfInvertible C)
        (gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C) (v : ℤ)
        ((chernPolynomialClass C sX E
          (MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1)) v) =
      (chernPolynomialClass C (i ≫ sX) ((Scheme.Modules.pullback i).obj E)
          (MvPolynomial.monomial (m.mapDomain fun i => some (Nat.succPNat i.val)) 1)) v
  rw [← TotalChowClass.res_apply_eq_chowCohomologyRestrictionOfEq,
    res_chernPolynomialClass_of_rank C sX E i rfl s,
    chernPolynomialClass_eq_ofRank C (i ≫ sX) ((Scheme.Modules.pullback i).obj E) s]

/-- The regular Gysin map of a regular closed immersion commutes with cap product by a Chern
polynomial class: pulling the class back along the immersion turns `E` into its pullback. -/
theorem regularGysin_totalCap_chernEval (C : ChowSituation.{u})
    {Z X : Scheme.{u}} (sX : X ⟶ C.S) [LocallyOfFiniteType sX]
    (i : Z ⟶ X) [IsClosedImmersion i] [LocallyOfFiniteType i] {r : ℕ}
    (hreg : IsRegularClosedImmersionOfCodim i r)
    (E : X.Modules) [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E]
    {s : ℕ}
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback i).obj E) s]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback i).obj E)]
    (L : Z.Modules) [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} L]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} L s]
    (eL : L ≅ (Scheme.Modules.pullback i).obj E)
    {rP : ℕ} (P : MvPolynomial (Fin rP) ℚ) (v : ℕ)
    (β : DirectSum ℤ fun j : ℤ => ℚ ⊗[ℤ] chowGroup C sX j)
    (hlci : IsLocalCompleteIntersectionMorphism i) (h : GysinMapExists i) :
    regularGysin C sX i hreg (totalCap C sX v (chernEval C sX E P) β) =
      totalCap C (i ≫ sX) v (chernEval C (i ≫ sX) L P) (regularGysin C sX i hreg β) := by
  have hEval : chernEval C (i ≫ sX) L P =
      chernEval C (i ≫ sX) ((Scheme.Modules.pullback i).obj E) P := by
    rw [chernEval_eq, chernEval_eq]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [chernPolynomialClass_eq_ofRank C (i ≫ sX) L s,
      chernPolynomialClass_eq_ofRank C (i ≫ sX) ((Scheme.Modules.pullback i).obj E) s,
      chernPolynomialClassOfRank_congr_of_iso (s := s) C (i ≫ sX) eL _]
  have hy : ((chowCohomologyRestrictionOfEq C (i ≫ sX) sX rfl (gysinSystemOfInvertible C)
        (gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C) (v : ℤ)).toIntLinearMap.baseChange
      ℚ) (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
        (TotalChowClass.componentAddHom C sX v).toIntLinearMap (chernEval C sX E P)) =
      TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
        (TotalChowClass.componentAddHom C (i ≫ sX) v).toIntLinearMap
        (chernEval C (i ≫ sX) L P) := by
    rw [chowCohomologyRestrictionOfEq_baseChange_chernEval (s := s) C sX i E P v, hEval]
  have hcap := LinearMap.congr_fun (lciGysinRationalComponent_comp_rationalChowCap
    C (i ≫ sX) sX rfl hlci h (r : ℤ) (v : ℤ)
    (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
      (TotalChowClass.componentAddHom C sX v).toIntLinearMap (chernEval C sX E P))) β
  have htot : totalCap C sX v (chernEval C sX E P) β =
      rationalChowCap C (gysinSystemOfInvertible C) sX (v : ℤ)
        (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
          (TotalChowClass.componentAddHom C sX v).toIntLinearMap
          (chernEval C sX E P)) β :=
    LinearMap.congr_fun (totalCap_eq C sX v (chernEval C sX E P)) β
  have htot' : totalCap C (i ≫ sX) v (chernEval C (i ≫ sX) L P)
        (regularGysin C sX i hreg β) =
      rationalChowCap C (gysinSystemOfInvertible C) (i ≫ sX) (v : ℤ)
        (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
          (TotalChowClass.componentAddHom C (i ≫ sX) v).toIntLinearMap
          (chernEval C (i ≫ sX) L P))
        (lciGysinRationalComponent C (i ≫ sX) sX rfl hlci h (r : ℤ) β) := by
    rw [regularGysin_eq_lciGysinRationalComponent C sX i hreg hlci h]
    exact LinearMap.congr_fun (totalCap_eq C (i ≫ sX) v (chernEval C (i ≫ sX) L P)) _
  calc regularGysin C sX i hreg (totalCap C sX v (chernEval C sX E P) β)
      = lciGysinRationalComponent C (i ≫ sX) sX rfl hlci h (r : ℤ)
          (rationalChowCap C (gysinSystemOfInvertible C) sX (v : ℤ)
            (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
              (TotalChowClass.componentAddHom C sX v).toIntLinearMap
              (chernEval C sX E P)) β) := by
        rw [htot, regularGysin_eq_lciGysinRationalComponent C sX i hreg hlci h]
    _ = rationalChowCap C (gysinSystemOfInvertible C) (i ≫ sX) (v : ℤ)
          (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
            (TotalChowClass.componentAddHom C (i ≫ sX) v).toIntLinearMap
            (chernEval C (i ≫ sX) L P))
          (lciGysinRationalComponent C (i ≫ sX) sX rfl hlci h (r : ℤ) β) := by
        rw [hy] at hcap
        exact hcap
    _ = totalCap C (i ≫ sX) v (chernEval C (i ≫ sX) L P)
          (regularGysin C sX i hreg β) := htot'.symm

end HodgeAtoms.SchemeGRR
