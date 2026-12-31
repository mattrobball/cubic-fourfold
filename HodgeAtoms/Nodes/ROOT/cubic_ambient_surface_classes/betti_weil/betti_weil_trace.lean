module

public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_first_chern_data
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_axioms_basic
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_projective_bundle
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_divisor_axiom
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_kunneth_global
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_blowup_axiom
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_global_sections
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_finite_projection
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.WeilCohomologyTheoryOfWeilChern
public import StacksFrontier.AlgebraicGeometry.WeilDeRham.TraceAxiomAlgClosed
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.ZeroCycleTraceDegree
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.WeilDataIsoTransport
public import StacksFrontier.AlgebraicGeometry.WeilDeRham.ProjectiveSpacePointClassChernCharacter
import StacksFrontier.AlgebraicGeometry.WeilDeRham.FiniteProjectionToProjectiveSpace
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity
import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
import StacksFrontier.AlgebraicGeometry.InvertibleRankOneScheme.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf
import StacksFrontier.AlgebraicGeometry.Chow.ChernCapDivisorInduction
import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.SmoothComparison
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.IteratedCap
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.EquidimensionalCorrespondence
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DirectSum MonoidalCategory
open Stacks.WeilCohomology Stacks.WeilCohomology.SmoothProjectiveScheme Stacks.Chow
open scoped TensorProduct

namespace HodgeAtoms.BettiWeil

/-- The rational Betti cohomology `WeilChernData ℂ ℚ`, assembling axioms (A1)–(A7) from
`betti_axioms_basic`, `betti_projective_bundle`, `betti_divisor_axiom`, `betti_kunneth_global`,
`betti_global_sections`, `betti_finite_projection`, and `betti_blowup_axiom`. -/
abbrev bettiWeil : WeilChernData ℂ ℚ where
  toFirstChernClassData := bettiFirstChernClassData
  coproduct := betti_coproductAxiom
  pullback := betti_pullbackAxiom
  projectiveBundle := betti_projectiveBundleAxiom
  divisor := betti_divisorAxiom
  kunneth := betti_kunnethAxiom
  trace := Stacks.WeilDeRham.traceAxiom_cycleClass_of_isAlgClosed
    (bettiFirstChernClassData.isCohomologicalChernCharacter_chernCharacterOf
      betti_coproductAxiom betti_pullbackAxiom betti_projectiveBundleAxiom betti_divisorAxiom)
    betti_coproductAxiom betti_pullbackAxiom betti_projectiveBundleAxiom
    betti_kunnethAxiom betti_globalSectionsAxiom betti_finiteProjectionInjective
  blowup := betti_blowupAxiom

/-- The rational Betti Weil cohomology theory on smooth projective complex schemes. -/
def bettiWeilTheory : WeilCohomologyTheory ℂ ℚ :=
  bettiWeil.toWeilCohomologyTheory betti_globalSectionsAxiom

/-- The canonical coordinate on the Tate line `ℚ` normalized so that `tateTwistCoordinates`
in twist `1` agrees on the nose with `bettiUntwist`. -/
def bettiCoord : ℚ ≃ₗ[ℚ] ℚ :=
  (LinearEquiv.refl ℚ ℚ).trans
    (LinearEquiv.smulOfUnit
      (Units.mk0
        (tateTwistCoordinates (LinearEquiv.refl ℚ ℚ) 1 ((bettiUntwist ℚ 1).symm 1))
        (by
          intro h0
          have h1 : (bettiUntwist ℚ 1).symm 1 = 0 :=
            (tateTwistCoordinates (LinearEquiv.refl ℚ ℚ) 1).injective
              (h0.trans (map_zero _).symm)
          have h2 : (1 : ℚ) = 0 := by simpa using congrArg (bettiUntwist ℚ 1) h1
          exact one_ne_zero h2))⁻¹)

/-- In twist `1`, `tateTwistCoordinates bettiCoord 1` agrees on the nose with `bettiUntwist`. -/
theorem tateTwistCoordinates_bettiCoord_one (V : Type 0) [AddCommGroup V] [Module ℚ V]
    (z : tateTwist ℚ ℚ V 1) :
    tateTwistCoordinates bettiCoord 1 z = bettiUntwist V 1 z := by
  let u0 : ℚ := tateTwistCoordinates (LinearEquiv.refl ℚ ℚ) 1 ((bettiUntwist ℚ 1).symm 1)
  have hu0 : u0 ≠ 0 := by
    intro h0
    have h1 : (bettiUntwist ℚ 1).symm 1 = 0 :=
      (tateTwistCoordinates (LinearEquiv.refl ℚ ℚ) 1).injective (h0.trans (map_zero _).symm)
    have h2 : (1 : ℚ) = 0 := by simpa using congrArg (bettiUntwist ℚ 1) h1
    exact one_ne_zero h2
  have hbase : tateTwistCoordinates bettiCoord 1 ((bettiUntwist ℚ 1).symm 1) = 1 := by
    have hscale : ∀ x : tateTwist ℚ ℚ ℚ 1,
        tateTwistCoordinates bettiCoord 1 x = u0⁻¹ * tateTwistCoordinates (LinearEquiv.refl ℚ ℚ) 1 x := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul a l =>
        rw [tateTwistCoordinates_tmul, tateTwistCoordinates_tmul, bettiCoord,
          tateLineCoordinates_smulOfUnit]
        simp only [zpow_one, Units.val_inv_eq_inv_val, Units.val_mk0, smul_eq_mul]
        ring
      | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add]
    rw [hscale]
    exact inv_mul_cancel₀ hu0
  let v : V := bettiUntwist V 1 z
  let f : ℚ →ₗ[ℚ] V := LinearMap.toSpanSingleton ℚ V v
  have hz : z = tateTwistMap (L := ℚ) f 1 ((bettiUntwist ℚ 1).symm 1) := by
    apply (bettiUntwist V 1).injective
    rw [bettiUntwist_tateTwistMap, LinearEquiv.apply_symm_apply]
    simp [f, v]
  rw [hz, tateTwistCoordinates_map, hbase, bettiUntwist_tateTwistMap, LinearEquiv.apply_symm_apply]

/-- `tateTwistCoordinates bettiCoord` commutes with `tateCup` for the trivial Tate line `ℚ`. -/
theorem bettiUntwist_tateCup {U V W : Type 0} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (cup : U →ₗ[ℚ] V →ₗ[ℚ] W) (n m k : ℤ) (h : n + m = k)
    (u : tateTwist ℚ ℚ U n) (v : tateTwist ℚ ℚ V m) :
    tateTwistCoordinates bettiCoord k (tateCup (Module.finrank_self ℚ) cup n m k h u v) =
      cup (tateTwistCoordinates bettiCoord n u) (tateTwistCoordinates bettiCoord m v) := by
  rw [tateCup, tateCupWith_eq (tateLineCoordinate (Module.finrank_self ℚ)) bettiCoord]
  simp [tateCupWith]

/-- Canonical map sending a rational Betti class in `H^n(X(ℂ), ℚ)` into the twisted graded piece
`H^z(X)(m)` (for `(n : ℤ) = z`) of `bettiWeil.toWeilData` via `bettiCoord`. -/
def bettiToTw (X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    (n : ℕ) (z : ℤ) (hz : (n : ℤ) = z) (m : ℤ) :
    bettiNatPiece X n →ₗ[ℚ] tateTwist ℚ ℚ (bettiGrade X z) m where
  toFun α := (tateTwistCoordinates bettiCoord m).symm
    ⟨DirectSum.of (bettiNatPiece X) n α, hz ▸ of_mem_bettiGrade X n α⟩
  map_add' α β := by
    rw [← map_add]
    congr 1
    exact Subtype.ext (map_add _ α β)
  map_smul' r α := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    exact Subtype.ext (by
      change DirectSum.of (bettiNatPiece X) n (r • α) = r • DirectSum.of (bettiNatPiece X) n α
      rw [← DirectSum.lof_eq_of ℚ, map_smul, DirectSum.lof_eq_of])

/-- Reading `bettiToTw` in `bettiCoord` coordinates recovers `DirectSum.of`. -/
theorem tateTwistCoordinates_bettiToTw (X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    (n : ℕ) (z : ℤ) (hz : (n : ℤ) = z) (m : ℤ) (α : bettiNatPiece X n) :
    (tateTwistCoordinates (V := bettiGrade X z) bettiCoord m (bettiToTw X n z hz m α) :
      bettiCohomology X) = DirectSum.of (bettiNatPiece X) n α := by
  simp only [bettiToTw, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]

/-- `bettiToTw` intertwines the twisted cup product of `bettiWeil.toWeilData` with the TauCeti
singular cup product. -/
theorem bettiToTw_cup (X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    (p q : ℕ) (zp zq zn : ℤ) (hp : (p : ℤ) = zp) (hq : (q : ℤ) = zq)
    (hn : ((p + q : ℕ) : ℤ) = zn) (hsum : zp + zq = zn)
    (s t : ℤ) (α : bettiNatPiece X p) (β : bettiNatPiece X q) :
    bettiWeil.toWeilData.cupTw X zp zq zn hsum s t (s + t) rfl
        (bettiToTw X p zp hp s α) (bettiToTw X q zq hq t β) =
      bettiToTw X (p + q) zn hn (s + t)
        ((bettiSpace X).singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
          (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q (p + q) rfl α β) := by
  apply (tateTwistCoordinates (V := bettiGrade X zn) bettiCoord (s + t)).injective
  refine (bettiUntwist_tateCup
    (bettiWeil.toWeilData.cup X zp zq zn hsum)
    s t (s + t) rfl (bettiToTw X p zp hp s α) (bettiToTw X q zq hq t β)).trans ?_
  apply Subtype.ext
  change ((tateTwistCoordinates (V := bettiGrade X zp) bettiCoord s (bettiToTw X p zp hp s α) :
      bettiCohomology X) *
      (tateTwistCoordinates (V := bettiGrade X zq) bettiCoord t (bettiToTw X q zq hq t β) :
      bettiCohomology X)) = _
  simp only [bettiToTw, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
  exact TopCat.of_mul_of_singularCohomology (bettiSpace X) α β

/-- `bettiToTw` intertwines the twisted pullback of `bettiWeil.toWeilData` with
`TopCat.singularCohomologyMap`. -/
theorem bettiToTw_pull {X Y : (SmoothProjectiveScheme ℂ).FullSubcategory} (f : X ⟶ Y)
    (n : ℕ) (z : ℤ) (hz : (n : ℤ) = z) (m : ℤ) (α : bettiNatPiece Y n) :
    bettiWeil.toWeilData.pullTw f z m (bettiToTw Y n z hz m α) =
      bettiToTw X n z hz m ((TopCat.singularCohomologyMap (bettiMap f) n).hom α) := by
  apply (tateTwistCoordinates (V := bettiGrade X z) bettiCoord m).injective
  refine (tateTwistCoordinates_map bettiCoord m (bettiWeil.toWeilData.pullDeg f z)
    (bettiToTw Y n z hz m α)).trans ?_
  apply Subtype.ext
  change bettiPull f
    ((tateTwistCoordinates (V := bettiGrade Y z) bettiCoord m (bettiToTw Y n z hz m α) :
      bettiCohomology Y)) = _
  simp only [bettiToTw, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
  exact bettiPull_of f n α

/-- Comparing `capPow` of `invCap (pullback (𝟙 X) L)` on `𝟙 X ≫ X.obj.hom` with
`iteratedFirstChernCap ℂ X.obj.hom (fun _ => L)`. -/
theorem capPow_invCap_heq_iteratedFirstChernCap
    (X : (SmoothProjectiveScheme ℂ).FullSubcategory) (d : ℕ)
    (L : X.obj.left.Modules)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      X.obj.left.sheaf.obj X.obj.left.ringCatSheaf.property L]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      X.obj.left.sheaf.obj X.obj.left.ringCatSheaf.property
      ((Scheme.Modules.pullback (𝟙 X.obj.left)).obj L)] :
    haveI : IsProper X.obj.hom := (SmoothProjectiveScheme.isProjective X).isProper
    capPow (fieldChowSituation ℂ) (𝟙 X.obj.left ≫ X.obj.hom)
        (invCap (fieldChowSituation ℂ) (𝟙 X.obj.left ≫ X.obj.hom)
          ((Scheme.Modules.pullback (𝟙 X.obj.left)).obj L)) d (d : ℤ) ((d : ℤ) - d)
        (by ring) (fundamentalChowClass (fieldChowSituation ℂ) (𝟙 X.obj.left ≫ X.obj.hom) d) ≍
      Stacks.AlgebraicGeometry.iteratedFirstChernCap ℂ X.obj.hom (fun _ : Fin d => L)
        (fundamentalChowClass (fieldChowSituation ℂ) X.obj.hom d) := by
  have : IsProper X.obj.hom := (SmoothProjectiveScheme.isProjective X).isProper
  have hgen : ∀ (s' : X.obj.left ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType s']
      (hs' : s' = X.obj.hom) (M : X.obj.left.Modules)
      [Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
        X.obj.left.sheaf.obj X.obj.left.ringCatSheaf.property M]
      (eM : M ≅ L) (n : ℕ) (a m : ℤ) (h : a = m + n)
      (x : chowGroup (fieldChowSituation ℂ) s' a)
      (y : chowGroup (fieldChowSituation ℂ) X.obj.hom
        (m + ((List.replicate n (invCap (fieldChowSituation ℂ) X.obj.hom L)).length : ℤ)))
      (hxy : x ≍ y),
      capPow (fieldChowSituation ℂ) s' (invCap (fieldChowSituation ℂ) s' M) n a m h x ≍
        iteratedChernCapOnChow (fieldChowSituation ℂ) X.obj.hom
          (List.replicate n (invCap (fieldChowSituation ℂ) X.obj.hom L)) m y := by
    intro s' _ hs' M _ eM n
    subst hs'
    induction n with
    | zero =>
      intro a m h x y hxy
      change chowGroupCast (fieldChowSituation ℂ) X.obj.hom _ x ≍ _
      exact (chowGroupCast_heq (fieldChowSituation ℂ) X.obj.hom _ x).trans
        (hxy.trans (iteratedChernCapOnChow_replicate_zero_heq (fieldChowSituation ℂ) X.obj.hom
          (invCap (fieldChowSituation ℂ) X.obj.hom L) m y).symm)
    | succ n ih =>
      intro a m h x y hxy
      let O := invCap (fieldChowSituation ℂ) X.obj.hom L
      let OM := invCap (fieldChowSituation ℂ) X.obj.hom M
      have hstep : capPow (fieldChowSituation ℂ) X.obj.hom OM (n + 1) a m h x =
          capPow (fieldChowSituation ℂ) X.obj.hom OM n (a - 1) m (by push_cast at h; omega)
            (OM.capOnChow (fieldChowSituation ℂ) X.obj.hom (a - 1)
              (chowGroupCast (fieldChowSituation ℂ) X.obj.hom (show a = a - 1 + 1 by ring) x)) := rfl
      rw [hstep]
      let y' : chowGroup (fieldChowSituation ℂ) X.obj.hom (m + (n : ℤ) + 1) :=
        chowGroupCast (fieldChowSituation ℂ) X.obj.hom (by simp; ring) y
      let z : chowGroup (fieldChowSituation ℂ) X.obj.hom (m + ((List.replicate n O).length : ℤ)) :=
        chowGroupCast (fieldChowSituation ℂ) X.obj.hom (by simp)
          (O.capOnChow (fieldChowSituation ℂ) X.obj.hom (m + (n : ℤ)) y')
      have hrep := iteratedChernCapOnChow_replicate_succ_heq' (fieldChowSituation ℂ) X.obj.hom
        O n m y y' (chowGroupCast_heq (fieldChowSituation ℂ) X.obj.hom _ y).symm z
        (chowGroupCast_heq (fieldChowSituation ℂ) X.obj.hom _ _)
      rw [hrep]
      refine ih (a - 1) m (by push_cast at h; omega) _ z ?_
      have hcongr := invCap_capOnChow_congr (fieldChowSituation ℂ) X.obj.hom M L eM (a - 1)
        (chowGroupCast (fieldChowSituation ℂ) X.obj.hom (show a = a - 1 + 1 by ring) x)
      rw [hcongr]
      refine (capOnChow_heq (fieldChowSituation ℂ) X.obj.hom O
        (show a - 1 = m + (n : ℤ) by push_cast at h; omega) ?_).trans
        (chowGroupCast_heq (fieldChowSituation ℂ) X.obj.hom _ _).symm
      exact (chowGroupCast_heq (fieldChowSituation ℂ) X.obj.hom _ x).trans
        (hxy.trans (chowGroupCast_heq (fieldChowSituation ℂ) X.obj.hom _ y).symm)
  have hfund : fundamentalChowClass (fieldChowSituation ℂ) (𝟙 X.obj.left ≫ X.obj.hom) d ≍
      fundamentalChowClass (fieldChowSituation ℂ) X.obj.hom d := by
    have : ∀ (s₁ s₂ : X.obj.left ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType s₁]
        [LocallyOfFiniteType s₂] (hs : s₁ = s₂),
        fundamentalChowClass (fieldChowSituation ℂ) s₁ d ≍
          fundamentalChowClass (fieldChowSituation ℂ) s₂ d := by
      rintro s₁ _ _ _ rfl; rfl
    exact this _ _ (Category.id_comp X.obj.hom)
  have h1 := hgen (𝟙 X.obj.left ≫ X.obj.hom) (Category.id_comp X.obj.hom)
    ((Scheme.Modules.pullback (𝟙 X.obj.left)).obj L)
    ((Scheme.Modules.pullbackId X.obj.left).app L) d (d : ℤ) ((d : ℤ) - d) (by ring)
    (fundamentalChowClass (fieldChowSituation ℂ) (𝟙 X.obj.left ≫ X.obj.hom) d)
    (chowGroupCast (fieldChowSituation ℂ) X.obj.hom (by simp)
      (fundamentalChowClass (fieldChowSituation ℂ) X.obj.hom d))
    (hfund.trans (chowGroupCast_heq (fieldChowSituation ℂ) X.obj.hom _ _).symm)
  have hlist : List.replicate d (invCap (fieldChowSituation ℂ) X.obj.hom L) =
      List.ofFn (fun _ : Fin d => invCap (fieldChowSituation ℂ) X.obj.hom L) :=
    (List.ofFn_const d (invCap (fieldChowSituation ℂ) X.obj.hom L)).symm
  refine h1.trans ?_
  refine (iteratedChernCapOnChow_heq_of_eq (fieldChowSituation ℂ) X.obj.hom hlist ((d : ℤ) - d)
    (y := chowGroupCast (fieldChowSituation ℂ) X.obj.hom (by simp)
      (fundamentalChowClass (fieldChowSituation ℂ) X.obj.hom d))
    ((chowGroupCast_heq _ _ _ _).trans (chowGroupCast_heq _ _ _ _).symm)).trans ?_
  exact iteratedChernCapOnChow_heq (fieldChowSituation ℂ) X.obj.hom
    (List.ofFn fun _ : Fin d => invCap (fieldChowSituation ℂ) X.obj.hom L)
    (show (d : ℤ) - d = 0 by ring)
    ((chowGroupCast_heq _ _ _ _).trans (chowGroupCast_heq _ _ _ _).symm)

/-- For a nonempty equidimensional smooth projective `X` of dimension `d`, `codimensionToRationalChow`
of `zeroCycleToCodimension α₀` is `DirectSum.of _ 0 (1 ⊗ₜ α₀)`. -/
theorem codimensionToRationalChow_zeroCycleToCodimension
    (X : (SmoothProjectiveScheme ℂ).FullSubcategory) (d : ℕ)
    [CompactSpace X.obj.left]
    (hX : IsNonemptyEquidimensional X d)
    (α₀ : chowGroup (fieldChowSituation ℂ) X.obj.hom 0) :
    haveI : Smooth X.obj.hom := X.property.1
    codimensionToRationalChow ℂ X.obj.hom d (zeroCycleToCodimension X.obj.hom d α₀) =
      DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup (fieldChowSituation ℂ) X.obj.hom j) 0
        ((1 : ℚ) ⊗ₜ[ℤ] α₀) := by
  have : Smooth X.obj.hom := X.property.1
  refine Eq.trans ?_ (sum_rationalIncludePart_rationalRestrictPart ℂ X.obj.hom
    (DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup (fieldChowSituation ℂ) X.obj.hom j) 0
      ((1 : ℚ) ⊗ₜ[ℤ] α₀)))
  rw [codimensionToRationalChow_apply]
  refine Finset.sum_congr rfl fun e he => ?_
  have hed : e = d := by
    by_contra hne
    have hEmpty := isEmpty_dimPart_of_ne X.obj.hom hX.relativeDimension hne
    obtain ⟨x, hx⟩ := (mem_nonemptyDimParts ℂ X.obj.hom).1 he
    exact hEmpty.elim ⟨x, hx⟩
  subst hed
  congr 1
  rw [rationalRestrictPart, rationalChowMap_of_tmul]
  simp only [zeroCycleToCodimension, AddMonoidHom.pi_apply, sub_self, dite_eq_left,
    AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
  have hof_heq : ∀ (a b : ℤ) (h : a = b)
      (x : ℚ ⊗[ℤ] chowGroup (fieldChowSituation ℂ) (partBase X.obj.hom e) a)
      (y : ℚ ⊗[ℤ] chowGroup (fieldChowSituation ℂ) (partBase X.obj.hom e) b),
      x ≍ y →
      DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup (fieldChowSituation ℂ) (partBase X.obj.hom e) j)
        a x =
      DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup (fieldChowSituation ℂ) (partBase X.obj.hom e) j)
        b y := by
    rintro a _ rfl x _ rfl; rfl
  exact hof_heq _ _ (by ring) _ _
    (Stacks.WeilDeRham.tmul_chowGroup_heq (fieldChowSituation ℂ) (partBase X.obj.hom e)
      (by ring) (1 : ℚ) (chowGroupDegreeEquiv_heq _ _ _ _))

/-- On an integral smooth projective complex variety `X` of dimension `d`, the Weil trace map
`bettiWeil.toWeilData.trace X d hX` read through `bettiToTw` agrees with evaluation on the
rational fundamental class `rationalFundamentalClass d X.obj`. -/
theorem bettiWeil_trace_eq_kronecker_fundamentalClass
    (X : (SmoothProjectiveScheme ℂ).FullSubcategory) (d : ℕ)
    [AlgebraicGeometry.IsIntegral X.obj.left]
    [SmoothOfRelativeDimension d X.obj.hom]
    [AlgebraicGeometry.IsProjective X.obj.hom]
    (hX : IsNonemptyEquidimensional X d)
    (α : bettiNatPiece X (2 * d)) :
    bettiWeil.toWeilData.trace X d hX
        (bettiToTw X (2 * d) (2 * (d : ℤ)) (by push_cast; rfl) d α) =
      ((bettiSpace X).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ (2 * d) α).hom (HodgeAtoms.rationalFundamentalClass d X.obj) := by
  classical
  have : Smooth X.obj.hom := X.property.1
  have : IsProper X.obj.hom := (SmoothProjectiveScheme.isProjective X).isProper
  have : IsNoetherian X.obj.left := AlgebraicGeometry.isNoetherian_of_isProjective X.obj
  have : CompactSpace X.obj.left := inferInstance
  have hdimX : topologicalKrullDim X.obj.left = (d : WithBot ℕ∞) :=
    Stacks.AlgebraicGeometry.topologicalKrullDim_eq_of_relativeDimension X.obj.hom
      hX.relativeDimension
  let W := bettiWeil.toWeilData
  let φ : bettiNatPiece X (2 * d) →ₗ[ℚ] ℚ :=
    (W.trace X d hX).comp (bettiToTw X (2 * d) (2 * (d : ℤ)) (by push_cast; rfl) d)
  -- Pick a finite morphism `f₀ : X ⟶ ℙ^d_ℂ` and pull back `𝒪(1)` to an ample line bundle `L`.
  obtain ⟨f₀, hf₀, hfin, _, _, _, _⟩ :=
    Stacks.WeilDeRham.exists_isFinite_syntomic_toProjectiveSpace_of_relativeDimension
      X.obj.hom X.property.2 d hX.relativeDimension
  have : IsFinite f₀ := hfin
  let : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ) :=
    MvPolynomial.gradedAlgebra
  let P := Stacks.WeilDeRham.projectiveSpace ℂ d
  let O1 : P.obj.left.Modules :=
    Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading ℂ d) 1
  have hO1_ag : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      P.obj.left.presheaf P.obj.left.ringCatSheaf.property O1 :=
    Stacks.WeilDeRham.isInvertible_twistingSheaf_polyGrading (R := ℂ) (d := d) 1
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      P.obj.left.presheaf P.obj.left.ringCatSheaf.property O1 := hO1_ag
  have hO1 : Stacks.SheafOfModules.IsInvertible
      P.obj.left.presheaf P.obj.left.ringCatSheaf.property O1 :=
    (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
      P.obj.left.presheaf P.obj.left.ringCatSheaf.property O1).2 hO1_ag
  have : Stacks.Ample.IsInvertibleModule P.obj.left O1 :=
    (Stacks.InvertibleRankOneScheme.isInvertibleModule_iff_isLocallyTrivial P.obj.left O1).2
      ((Stacks.InvertibleRankOneScheme.stacksIsInvertible_iff_isLocallyTrivial P.obj.left O1).1 hO1)
  let L : X.obj.left.Modules := (Scheme.Modules.pullback f₀).obj O1
  have hL_ag : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      X.obj.left.presheaf X.obj.left.ringCatSheaf.property L :=
    Stacks.WeilCohomology.isInvertible_pullback_obj f₀ O1 hO1_ag
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      X.obj.left.presheaf X.obj.left.ringCatSheaf.property L := hL_ag
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      X.obj.left.sheaf.obj X.obj.left.ringCatSheaf.property L := hL_ag
  have hL : Stacks.SheafOfModules.IsInvertible
      X.obj.left.presheaf X.obj.left.ringCatSheaf.property L :=
    (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
      X.obj.left.presheaf X.obj.left.ringCatSheaf.property L).2 hL_ag
  have hO1_amp : Stacks.AlgebraicGeometry.Scheme.Modules.IsAmple P.obj.left O1 :=
    (Stacks.AmpleBridge.isAmple_iff_isAmple P.obj.left O1).1
      (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one ℂ d)
  have hL_amp : Stacks.AlgebraicGeometry.Scheme.Modules.IsAmple X.obj.left L :=
    Stacks.AlgebraicGeometry.isAmple_pullback_of_isFinite f₀ O1 hO1_amp
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} L 1 :=
    Stacks.Chow.isFiniteLocallyFreeOfRank_one_of_isInvertible L
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0, 0, 0} L :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree L 1
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0}
      ((Scheme.Modules.pullback (𝟙 X.obj.left)).obj L) 1 :=
    Stacks.Chow.pullbackPreservesRank_of_isFiniteLocallyFreeOfRank L 1 (𝟙 X.obj.left)
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
      X.obj.left.sheaf.obj X.obj.left.ringCatSheaf.property
      ((Scheme.Modules.pullback (𝟙 X.obj.left)).obj L) :=
    Stacks.Chow.GenuineChern.isInvertible_of_rank_one ((Scheme.Modules.pullback (𝟙 X.obj.left)).obj L)
  let v : bettiNatPiece X (2 * d) :=
    (HodgeAtoms.singularCohomologyCupPower (bettiSpace X) (bettiC1OfSheaf X L hL)).1 d
  -- Evaluate the Kronecker pairing on `v`: it is the positive self-intersection number of `L`.
  have hv_kron :
      ((bettiSpace X).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ (2 * d) v).hom (HodgeAtoms.rationalFundamentalClass d X.obj) =
      (Stacks.AlgebraicGeometry.selfIntersectionNumber ℂ X.obj.hom (𝟙 X.obj.left) d hdimX.le L :
        ℚ) :=
    kronecker_c1_pow_eq_selfIntersectionNumber X d L hL
  have hpos : 0 < Stacks.AlgebraicGeometry.selfIntersectionNumber ℂ X.obj.hom (𝟙 X.obj.left) d
      hdimX.le L :=
    Stacks.AlgebraicGeometry.selfIntersectionNumber_pos ℂ X.obj.hom (𝟙 X.obj.left) d
      hdimX L hL_amp
  have hv_ne : ((bettiSpace X).singularKronecker (R := ModuleCat.of ℚ ℚ)
      (M := ModuleCat.of ℚ ℚ) ℚ (2 * d) v).hom (HodgeAtoms.rationalFundamentalClass d X.obj) ≠ 0 := by
    rw [hv_kron]
    exact Int.cast_ne_zero.mpr (ne_of_gt hpos)
  -- Define the zero-cycle class `α₀ = c₁(L)^d ∩ [X] ∈ CH_0(X)`.
  let α₀ : chowGroup (fieldChowSituation ℂ) X.obj.hom 0 :=
    Stacks.AlgebraicGeometry.iteratedFirstChernCap ℂ X.obj.hom (fun _ : Fin d => L)
      (fundamentalChowClass (fieldChowSituation ℂ) X.obj.hom d)
  have hdeg_α₀ :
      chowDegree (fieldChowSituation ℂ) (fun _ => rfl) X.obj.hom (IsLocalRing.closedPoint ℂ) α₀ =
        Stacks.AlgebraicGeometry.selfIntersectionNumber ℂ X.obj.hom (𝟙 X.obj.left) d hdimX.le L := by
    change Stacks.AlgebraicGeometry.capDegree ℂ X.obj.hom (fun _ : Fin d => L)
        (QuotientAddGroup.mk' (rationalEquivalences (fieldChowSituation ℂ) X.obj.hom d)
          (cycleAssociatedToClosedSubscheme (fieldChowSituation ℂ) X.obj.hom (𝟙 X.obj.left) d)) = _
    exact (Stacks.AlgebraicGeometry.intersectionNumber_eq_chowDegree_iteratedFirstChernCap
      ℂ X.obj.hom (𝟙 X.obj.left) d hdimX (fun _ : Fin d => L)).symm
  have hcodim_ch :
      codimensionToRationalChow ℂ X.obj.hom d (zeroCycleToCodimension X.obj.hom d α₀) =
        d.factorial • rationalChernCharacterComponentCap (fieldChowSituation ℂ) X.obj.hom d
          ((1 : ℚ) ⊗ₜ[ℤ] Stacks.AlgebraicGeometry.VectorBundleKZero.classOf X.obj.left L)
          (Stacks.Chow.rationalFundamentalClass (fieldChowSituation ℂ) X.obj.hom) := by
    rw [codimensionToRationalChow_zeroCycleToCodimension X d hX α₀,
      rationalChernCharacterComponentCap_tmul, one_smul,
      rationalFundamentalClass_eq_of_relativeDimension ℂ X.obj.hom hX.relativeDimension,
      chernCharacterVectorBundle_classOf (fieldChowSituation ℂ) X.obj.hom L d]
    unfold chernCharacterOfFiniteLocallyFree
    rw [rationalChowCap_of_tmul, mul_one]
    have hof_heq : ∀ (a b : ℤ) (h : a = b)
        (x : ℚ ⊗[ℤ] chowGroup (fieldChowSituation ℂ) X.obj.hom a)
        (y : ℚ ⊗[ℤ] chowGroup (fieldChowSituation ℂ) X.obj.hom b),
        x ≍ y →
        DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup (fieldChowSituation ℂ) X.obj.hom j) a x =
        DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup (fieldChowSituation ℂ) X.obj.hom j) b y := by
      rintro a _ rfl x _ rfl; rfl
    have hof : DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup (fieldChowSituation ℂ) X.obj.hom j)
        ((d : ℤ) - d) (((d.factorial : ℚ)⁻¹) ⊗ₜ[ℤ]
          chowCohomologyCap (fieldChowSituation ℂ) (gysinSystemOfInvertible _) X.obj.hom d
            (powerSumClassOfFiniteLocallyFree (fieldChowSituation ℂ) X.obj.hom L d) d
            (fundamentalChowClass (fieldChowSituation ℂ) X.obj.hom d)) =
        DirectSum.of (fun j : ℤ => ℚ ⊗[ℤ] chowGroup (fieldChowSituation ℂ) X.obj.hom j) 0
          (((d.factorial : ℚ)⁻¹) ⊗ₜ[ℤ] α₀) := by
      refine hof_heq _ _ (by ring) _ _ ?_
      refine Stacks.WeilDeRham.tmul_chowGroup_heq (fieldChowSituation ℂ) X.obj.hom (by ring) _ ?_
      refine (Stacks.WeilDeRham.chowCohomologyCap_powerSumClassOfFiniteLocallyFree_heq
        (fieldChowSituation ℂ) X.obj.hom L d d
        (fundamentalChowClass (fieldChowSituation ℂ) X.obj.hom d)).trans ?_
      rw [chowGroupCongr_fundamentalChowClass]
      exact capPow_invCap_heq_iteratedFirstChernCap X d L
    rw [hof, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, TensorProduct.smul_tmul', smul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d))]
  have hcyc_eq : W.cycleClass X d (zeroCycleToCodimension X.obj.hom d α₀) =
      bettiToTw X (2 * d) (2 * (d : ℤ)) (by push_cast; rfl) d v := by
    have hγ := bettiWeil.isCohomologicalChernCharacter.codimensionCycleClass_eq_nsmul
      betti_coproductAxiom betti_projectiveBundleAxiom X d
      (zeroCycleToCodimension X.obj.hom d α₀)
      (Stacks.AlgebraicGeometry.VectorBundleKZero.classOf X.obj.left L) d.factorial hcodim_ch
    have hch : bettiWeil.chernCharacter X
        (Stacks.AlgebraicGeometry.VectorBundleKZero.classOf X.obj.left L) d =
        bettiFirstChernClassData.expTw X
          (bettiC1 X (picardClassOf ((toScheme ℂ).obj X) L hL_ag)) d :=
      congrFun (bettiWeil.isCohomologicalChernCharacter.2.2.2.2.2 X L hL_ag) d
    have htw_pow : ∀ n : ℕ,
        tateTwistCoordinates bettiCoord n
          (bettiFirstChernClassData.twistPow X
            (bettiC1 X (picardClassOf ((toScheme ℂ).obj X) L hL_ag)) n) =
        DirectSum.of (bettiNatPiece X) (2 * n)
          ((HodgeAtoms.singularCohomologyCupPower (bettiSpace X) (bettiC1OfSheaf X L hL)).1 n) := by
      intro n
      induction n with
      | zero =>
        refine (tateTwistCoordinates_zero bettiCoord (bettiFirstChernClassData.unitTw X)).trans ?_
        rw [FirstChernClassData.unitTw, LinearEquiv.apply_symm_apply,
          (HodgeAtoms.singularCohomologyCupPower (bettiSpace X) _).2.1]
        exact (TopCat.one_singularCohomology (bettiSpace X)).trans
          (congrArg (DirectSum.of (bettiNatPiece X) 0)
            (TopCat.singularCohomologyZeroOne_def (X := bettiSpace X) (k := ℚ)))
      | succ n ih =>
        change tateTwistCoordinates bettiCoord ((n + 1 : ℕ) : ℤ)
          (tateCup (Module.finrank_self ℚ) (bettiFirstChernClassData.cup X) (n : ℤ) 1
            ((n + 1 : ℕ) : ℤ) (by push_cast; ring)
            (bettiFirstChernClassData.twistPow X _ n)
            (bettiC1 X (picardClassOf ((toScheme ℂ).obj X) L hL_ag))) = _
        rw [bettiUntwist_tateCup, LinearMap.mul_apply', ih, tateTwistCoordinates_bettiCoord_one,
          bettiUntwist_bettiC1,
          (HodgeAtoms.singularCohomologyCupPower (bettiSpace X) _).2.2.1 n,
          TopCat.of_mul_of_singularCohomology]
        have hpc : bettiC1Piece X (picardClassOf ((toScheme ℂ).obj X) L hL_ag) =
            bettiC1OfSheaf X L hL :=
          bettiC1Piece_picardClass X L hL
        rw [hpc]
        rfl
    apply (tateTwistCoordinates (V := bettiGrade X (2 * (d : ℤ))) bettiCoord d).injective
    apply Subtype.ext
    have hsub := congrArg (tateTwistCoordinates (V := bettiCohomology X) bettiCoord d)
      (bettiWeil.isCohomologicalChernCharacter.tateTwistMap_toWeilData_cycleClass
        betti_coproductAxiom betti_projectiveBundleAxiom betti_kunnethAxiom bettiWeil.trace
        X d (zeroCycleToCodimension X.obj.hom d α₀))
    refine (tateTwistCoordinates_map bettiCoord d (bettiGrade X (2 * (d : ℤ))).subtype _).symm.trans
      (hsub.trans ?_)
    rw [hγ, hch, FirstChernClassData.expTw, map_nsmul, map_smul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)), one_smul, htw_pow d]
    simp only [bettiToTw, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
    rfl
  let ψ : bettiNatPiece X (2 * d) →ₗ[ℚ] ℚ :=
    { toFun := fun β => ((bettiSpace X).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ (2 * d) β).hom (HodgeAtoms.rationalFundamentalClass d X.obj)
      map_add' := fun a b => by rw [map_add, ModuleCat.hom_add, LinearMap.add_apply]
      map_smul' := fun r a => by rw [map_smul, ModuleCat.hom_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hv_trace : φ v = ψ v := by
    change W.trace X d hX (bettiToTw X (2 * d) (2 * (d : ℤ)) (by push_cast; rfl) d v) = _
    rw [← hcyc_eq,
      W.trace_cycleClass_zeroCycleToCodimension bettiWeilTheory.poincareDuality
        bettiWeilTheory.kunneth bettiWeilTheory.cycleClassAxiom hX (IsLocalRing.closedPoint ℂ) α₀,
      hdeg_α₀]
    exact hv_kron.symm
  exact congrArg (fun f : bettiNatPiece X (2 * d) →ₗ[ℚ] ℚ => f α)
    (kronecker_eq_of_eval_ne_zero X d φ ψ v hv_ne hv_trace)

end HodgeAtoms.BettiWeil
