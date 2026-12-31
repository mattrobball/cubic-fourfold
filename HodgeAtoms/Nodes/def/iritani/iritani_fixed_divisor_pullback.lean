module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Category.TopCat.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.borelLoopPullback.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactors_central_and_isUnit
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback.smul

public section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial TensorProduct
open scoped AlgebraicGeometry MonObj

/-- The Borel cohomology restriction maps are contravariantly functorial. -/
theorem borelRestriction_comp_coHom {R : Type} [CommRing R] (M : ModuleCat.{0} R)
    {Y Y' Y'' : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace Y'] [MulAction ℂˣ Y'] [ContinuousSMul ℂˣ Y'] [TopologicalSpace Y'']
    [MulAction ℂˣ Y''] [ContinuousSMul ℂˣ Y''] (f : C(Y, Y'))
    (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y) (h : C(Y', Y''))
    (hh : ∀ (t : ℂˣ) (y : Y'), h (t • y) = t • h y)
    (hfg : ∀ (t : ℂˣ) (y : Y), (h.comp f) (t • y) = t • (h.comp f) y) (k : ℕ)
    (x : borelCohomology M Y'' k) :
    (borelRestriction M (h.comp f) hfg k).hom x =
      (borelRestriction M f hf k).hom ((borelRestriction M h hh k).hom x) := by
  have hEq : borelRestriction M (h.comp f) hfg k =
      borelRestriction M (h.comp f) (fun t y => by simp [hf, hh]) k := by
    congr 1
  have hcomp : borelRestriction M (h.comp f) (fun t y => by simp [hf, hh]) k =
      borelRestriction M h hh k ≫ borelRestriction M f hf k :=
    borelRestriction_comp (M := M) (g := f) (hg := hf) (f := h) (hf := hh) k
  change (ModuleCat.Hom.hom (borelRestriction M (h.comp f) hfg k)) x = _
  rw [hEq, hcomp]
  rfl

/-- The Borel cohomology restriction along the identity is the identity. -/
theorem borelRestriction_id_coHom {R : Type} [CommRing R] (M : ModuleCat.{0} R)
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (k : ℕ)
    (hid : ∀ (t : ℂˣ) (y : Y), (ContinuousMap.id Y) (t • y) = t • (ContinuousMap.id Y) y)
    (x : borelCohomology M Y k) :
    (borelRestriction M (ContinuousMap.id Y) hid k).hom x = x := by
  have hmap : borelApproximationMap (ContinuousMap.id Y) hid k = 𝟙 (borelApproximation Y k) := by
    apply TopCat.ext
    intro z
    induction z using TauCeti.BalancedProduct.ind with
    | h e a =>
      change borelApproximationMap (ContinuousMap.id Y) hid k (TauCeti.BalancedProduct.mk ℂˣ e a) =
        TauCeti.BalancedProduct.mk ℂˣ e a
      rw [borelApproximationMap_mk]
      rfl
  rw [borelRestriction_eq_singularCohomologyMap]
  rw [show borelApproximationMap (ContinuousMap.id Y) hid k = 𝟙 (borelApproximation Y k) from hmap]
  exact congrArg (fun g => g.hom x) (TopCat.singularCohomologyMap_id (R := ModuleCat.of R R) (k := R)
    (M := M) (borelApproximation Y k) k)

/-- The Borel cohomology ring pullback of the identity is the identity. -/
theorem borelCohomologyRingPullback_id {R : Type} [CommRing R] {Y : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (hid : ∀ (t : ℂˣ) (y : Y), (ContinuousMap.id Y) (t • y) = t • (ContinuousMap.id Y) y)
    (x : BorelCohomologyRing Y R) :
    borelCohomologyRingPullback (R := R) (ContinuousMap.id Y) hid x = x := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of k a =>
    rw [← DirectSum.lof_eq_of R, borelCohomologyRingPullback_apply_of (f := ContinuousMap.id Y)
      (hf := hid) k a, borelRestriction_id_coHom (ModuleCat.of R R) k hid a]
  | add x y hx hy => rw [map_add, hx, hy]

/-- The loop pullback of the identity is the identity. -/
theorem borelLoopPullback_id {R : Type} [CommRing R] {Y : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (hid : ∀ (t : ℂˣ) (y : Y), (ContinuousMap.id Y) (t • y) = t • (ContinuousMap.id Y) y)
    (x : BorelLoopCohomologyRing Y R) :
    borelLoopPullback (R := R) (ContinuousMap.id Y) hid x = x := by
  rw [borelLoopPullback_apply]
  have hpoly : ((borelCohomologyRingPullback (R := R) (ContinuousMap.id Y) hid).toRingHom) =
      RingHom.id (BorelCohomologyRing Y R) := by
    apply RingHom.ext
    intro z
    exact borelCohomologyRingPullback_id (R := R) hid z
  rw [hpoly, Polynomial.map_id]

/-! ### The localized Borel pullback of the parameters and of units -/

/-- The localized Borel pullback sends the equivariant parameter `λ` to `λ`. -/
theorem localizedBorelPullback_localizedLambda {Y Y' : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] [TopologicalSpace Y'] [MulAction ℂˣ Y']
    [ContinuousSMul ℂˣ Y'] (f : C(Y, Y'))
    (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y) :
    localizedBorelPullback (R := ℂ) f hf (localizedLambda Y') = localizedLambda Y := by
  rw [localizedLambda_def Y', localizedLambda_def Y]
  exact (localizedBorelPullback (R := ℂ) f hf).commutes
    (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) (MvPolynomial.X true))

/-- The localized Borel pullback sends the Novikov loop parameter `z` to `z`. -/
theorem localizedBorelPullback_localizedZ {Y Y' : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] [TopologicalSpace Y'] [MulAction ℂˣ Y']
    [ContinuousSMul ℂˣ Y'] (f : C(Y, Y'))
    (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y) :
    localizedBorelPullback (R := ℂ) f hf (localizedZ Y') = localizedZ Y := by
  rw [localizedZ_def Y', localizedZ_def Y]
  exact (localizedBorelPullback (R := ℂ) f hf).commutes
    (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) (MvPolynomial.X false))

/-- The localized Borel pullback commutes with multiplication by the equivariant parameter `λ`. -/
theorem localizedBorelPullback_localizedLambda_mul {Y Y' : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] [TopologicalSpace Y'] [MulAction ℂˣ Y']
    [ContinuousSMul ℂˣ Y'] (f : C(Y, Y'))
    (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (x : LocalizedBorelLoopCohomology Y' ℂ) :
    localizedBorelPullback (R := ℂ) f hf (localizedLambda Y' * x) =
      localizedLambda Y * localizedBorelPullback (R := ℂ) f hf x := by
  rw [map_mul, localizedBorelPullback_localizedLambda f hf]

/-- The localized Borel pullback commutes with multiplication by the Novikov loop parameter `z`. -/
theorem localizedBorelPullback_localizedZ_mul {Y Y' : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] [TopologicalSpace Y'] [MulAction ℂˣ Y']
    [ContinuousSMul ℂˣ Y'] (f : C(Y, Y'))
    (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (x : LocalizedBorelLoopCohomology Y' ℂ) :
    localizedBorelPullback (R := ℂ) f hf (localizedZ Y' * x) =
      localizedZ Y * localizedBorelPullback (R := ℂ) f hf x := by
  rw [map_mul, localizedBorelPullback_localizedZ f hf]

/-- The localized Borel pullback of a unit is a unit. -/
theorem localizedBorelPullback_isUnit {Y Y' : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] [TopologicalSpace Y'] [MulAction ℂˣ Y']
    [ContinuousSMul ℂˣ Y'] (f : C(Y, Y'))
    (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    {x : LocalizedBorelLoopCohomology Y' ℂ} (hx : IsUnit x) :
    IsUnit (localizedBorelPullback (R := ℂ) f hf x) :=
  IsUnit.map (localizedBorelPullback (R := ℂ) f hf) hx

/-- The localized Borel pullback maps any power of `λ` to the same power of `λ`. -/
theorem localizedBorelPullback_localizedLambda_pow {Y Y' : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] [TopologicalSpace Y'] [MulAction ℂˣ Y']
    [ContinuousSMul ℂˣ Y'] (f : C(Y, Y'))
    (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y) (n : ℕ) :
    localizedBorelPullback (R := ℂ) f hf (localizedLambda Y' ^ n) = localizedLambda Y ^ n := by
  exact ((localizedBorelPullback (R := ℂ) f hf).map_pow (localizedLambda Y') n).trans
    (congrArg (· ^ n) (localizedBorelPullback_localizedLambda f hf))

/-! ### Units in the localized loop cohomology -/

/-- On any space `F`, `-λ + (c + a) z` is a unit in the localized loop cohomology. -/
theorem isUnit_neg_localizedLambda_add_smul_localizedZ (F : Type) [TopologicalSpace F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (c a : ℤ) :
    IsUnit ((-1 : ℂ) • localizedLambda F + ((c + a : ℤ) : ℂ) • localizedZ F) := by
  let p : MvPolynomial Bool ℂ :=
    MvPolynomial.C (-1 : ℂ) * MvPolynomial.X true +
      MvPolynomial.C (((c + a : ℤ) : ℂ)) * MvPolynomial.X false
  have hp_hom : p.IsHomogeneous 1 :=
    ((MvPolynomial.isHomogeneous_X ℂ true).C_mul (-1 : ℂ)).add
      ((MvPolynomial.isHomogeneous_X ℂ false).C_mul (((c + a : ℤ) : ℂ)))
  have hp_ne : p ≠ 0 := by
    intro h0
    have heval := congrArg (MvPolynomial.eval (fun b : Bool => if b then (1 : ℂ) else 0)) h0
    simp [p] at heval
  have hp_mem :
      p ∈ Submonoid.closure {q : MvPolynomial Bool ℂ | q ≠ 0 ∧ ∃ n : ℕ, q.IsHomogeneous n} :=
    Submonoid.subset_closure ⟨hp_ne, 1, hp_hom⟩
  have hp_unit :
      IsUnit (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) p) :=
    IsLocalization.map_units (HomogeneousParameterLocalization ℂ) ⟨p, hp_mem⟩
  have hC : ∀ (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z] (s : ℂ),
      algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology Z ℂ) (MvPolynomial.C s) =
        algebraMap ℂ (LocalizedBorelLoopCohomology Z ℂ) s := by
    intro Z _ _ _ s
    rw [MvPolynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply ℂ (MvPolynomial Bool ℂ)
      (LocalizedBorelLoopCohomology Z ℂ)]
  have hval :
      (algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ)) p =
        (-1 : ℂ) • localizedLambda F + ((c + a : ℤ) : ℂ) • localizedZ F := by
    rw [localizedLambda_def F, localizedZ_def F]
    simp only [p, map_add, map_mul, hC]
    rw [← Algebra.smul_def (-1 : ℂ), ← Algebra.smul_def (((c + a : ℤ) : ℂ))]
  have h : IsUnit ((algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ))
      ((algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)) p)) :=
    IsUnit.map (algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)) hp_unit
  rw [← IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
    (LocalizedBorelLoopCohomology F ℂ)] at h
  rw [hval] at h
  exact h


/-- The base normal factor `-masterNormalFactorX X c = λ - c z` is a unit in the localized loop
cohomology of `X`. -/
theorem isUnit_neg_masterNormalFactorX
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    {model : Σ G : Grp (Over (Spec (CommRingCat.of ℂ))), ModObj G.X
      (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))))}
    (g : degenerationGeometry X I model) (c : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
    IsUnit (-masterNormalFactorX X c) := by
  let : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  let : ContinuousSMul ℂˣ (ComplexPoint X) := trivialTorusAction_continuousSMul (ComplexPoint X)
  obtain ⟨⟨h, hu⟩, -⟩ := masterNormalFactors_central_and_isUnit X I r hr hcodim g c
  exact (IsUnit.map (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ)).subtype
      hu).neg

end HodgeAtoms
