module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeAtoms.Nodes.«def».chow.flat_pullback
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_weil_trace
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.betti_chow_class
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.chow_retraction
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_degrees_const.chow_zero_degree_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.inclusion_gysin_equivariance
import HodgeAtoms.Nodes.change.f9c2b36de02e2b3dd7b0ea71.borel_projection_formula

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular MonoidalCategory
open Stacks.WeilCohomology Stacks.WeilCohomology.SmoothProjectiveScheme
open HodgeAtoms.Chow.StacksHomotopyBridge
open scoped TensorProduct

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Extension of scalars of an additive map commutes with a change of index. -/
theorem baseChange_cast {M : Type*} [AddCommGroup M] {A : ℤ → Type*} [∀ n, AddCommGroup (A n)]
    {a b : ℤ} (h : a = b) (φ : M →+ A a) (x : ℚ ⊗[ℤ] M) :
    (h ▸ (φ.toIntLinearMap.baseChange ℚ x) : ℚ ⊗[ℤ] A b) =
      ((AddEquiv.cast (M := A) h).toAddMonoidHom.comp φ).toIntLinearMap.baseChange ℚ x := by
  subst h
  rfl

/-- A change of index after an additive map, on elements. -/
theorem cast_apply_eq {M : Type*} [AddCommGroup M] {A : ℤ → Type*} [∀ n, AddCommGroup (A n)]
    {a b : ℤ} (h : a = b) (φ : M →+ A a) (x : M) :
    ((AddEquiv.cast (M := A) h).toAddMonoidHom.comp φ) x = h ▸ φ x := by
  subst h
  rfl

/-- The map from Betti cohomology to the twisted graded piece is injective. -/
theorem BettiWeil.bettiToTw_injective (X : (SmoothProjectiveScheme ℂ).FullSubcategory) (n : ℕ) (z : ℤ)
    (hz : (n : ℤ) = z) (m : ℤ) : Function.Injective (bettiToTw X n z hz m) := by
  intro a b hab
  apply DirectSum.of_injective (β := bettiNatPiece X) n
  rw [← tateTwistCoordinates_bettiToTw X n z hz m a, ← tateTwistCoordinates_bettiToTw X n z hz m b, hab]

/-- Capping with the rational fundamental class is injective. -/
theorem cap_rationalFundamentalClass_injective (X : Over S) [IsProjective X.hom] [ConnectedSpace X.left]
    (m : ℕ) [SmoothOfRelativeDimension m X.hom] (p q : ℕ) (h : p + q = 2 * m) :
    Function.Injective fun u : (TopCat.of (ComplexPoint X)).singularCohomology
        (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p =>
      ((TopCat.of (ComplexPoint X)).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
        (λ_ (ModuleCat.of ℚ ℚ)).hom p q (2 * m) h u).hom (rationalFundamentalClass m X) := by
  let hC := complexChartTauOrientation m (ComplexPoint X)
  letI : ChartedSpace (Fin (2 * m) → ℝ) (ComplexPoint X) := Classical.choose hC
  rw [rationalFundamentalClass_eq_coeff m X]
  exact (tauCap_capFundamentalClass_bijective (K := ℚ) p q h
    (Classical.choose (Classical.choose_spec hC))).injective

/-- Let `p : R ⟶ X` and `p' : R ⟶ X'` be smooth, `X` and `X'` smooth projective, and `σ` a section of
`p`. If rational Chow classes `x` and `x'` have the same flat pullback to `R` and `u` is Poincaré dual to
`x'`, then the pullback of `u` along `σ ≫ p'` is Poincaré dual to `x`. -/
theorem cap_pullback_eq_projectiveCycleClass_of_flatPullback_eq (X X' R : Over S)
    [AlgebraicGeometry.IsIntegral X.left] [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ S)]
    [AlgebraicGeometry.IsIntegral X'.left] [IsLocallyNoetherian X'.left] [IsProjective X'.hom]
    [LocallyOfFiniteType (X'.left ↘ S)]
    (m m' e e' : ℕ) [SmoothOfRelativeDimension m X.hom] [SmoothOfRelativeDimension m' X'.hom]
    [IsSeparated R.hom] [QuasiCompact R.hom] [LocallyOfFiniteType (R.left ↘ S)] [IsLocallyNoetherian R.left]
    (p : R ⟶ X) (p' : R ⟶ X') [SmoothOfRelativeDimension e p.left] [SmoothOfRelativeDimension e' p'.left]
    [p.left.IsOver S] [p'.left.IsOver S] [Flat p.left] [Flat p'.left]
    [TauCeti.AlgebraicGeometry.PureRelativeDimension e p.left]
    [TauCeti.AlgebraicGeometry.PureRelativeDimension e' p'.left]
    (σ : X ⟶ R) (hσ : σ ≫ p = 𝟙 X) (c k k' : ℕ) (h : 2 * c + 2 * k = 2 * m)
    (h' : 2 * c + 2 * k' = 2 * m') (hk : (k' : ℤ) + e' = k + e)
    (x : ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left (k : ℤ))
    (x' : ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup X'.left (k' : ℤ))
    (hx : hk ▸ (Chow.ChowGroup.flatPullback ℂ p'.left e' (n := k')).toIntLinearMap.baseChange ℚ x' =
      (Chow.ChowGroup.flatPullback ℂ p.left e (n := k)).toIntLinearMap.baseChange ℚ x)
    (u : (TopCat.of (ComplexPoint X')).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * c))
    (hu : ((TopCat.of (ComplexPoint X')).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
        (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * c) (2 * k') (2 * m') h' u).hom (rationalFundamentalClass m' X') =
      projectiveCycleClass X' (k' : ℤ) x') :
    ((TopCat.of (ComplexPoint X)).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
        (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * c) (2 * k) (2 * m) h
        ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap (σ ≫ p'))) (2 * c)).hom u)).hom
          (rationalFundamentalClass m X) =
      projectiveCycleClass X (k : ℤ) x := by
  have hsX : Smooth X.hom := SmoothOfRelativeDimension.smooth m _
  have hsX' : Smooth X'.hom := SmoothOfRelativeDimension.smooth m' _
  have hcX : ConnectedSpace X.left := IrreducibleSpace.connectedSpace X.left
  have hcX' : ConnectedSpace X'.left := IrreducibleSpace.connectedSpace X'.left
  have hft : LocallyOfFiniteType (σ ≫ p').left := by
    have : LocallyOfFiniteType ((σ ≫ p').left ≫ X'.hom) := by
      rw [Over.w]; infer_instance
    exact locallyOfFiniteType_of_comp _ X'.hom
  obtain ⟨s, hs, hG⟩ := Chow.exists_section_retraction_gysin X X' R m m' e e' p p' σ hσ c k k'
    (by omega) (by omega) hk
  let Xs : (SmoothProjectiveScheme ℂ).FullSubcategory := ⟨X, ⟨hsX, stacksIsProjective_of_isProjective X.hom⟩⟩
  let Xs' : (SmoothProjectiveScheme ℂ).FullSubcategory := ⟨X', ⟨hsX', stacksIsProjective_of_isProjective X'.hom⟩⟩
  let f : Xs ⟶ Xs' := ObjectProperty.homMk (σ ≫ p')
  let γ : TauCeti.AlgebraicGeometry.Chow.ChowGroup X'.left (k' : ℤ) →+
      TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left (k : ℤ) :=
    s.comp ((AddEquiv.cast (M := fun n => TauCeti.AlgebraicGeometry.Chow.ChowGroup R.left n) hk).toAddMonoidHom.comp
      (Chow.ChowGroup.flatPullback ℂ p'.left e' (n := k')))
  have hγ : γ.toIntLinearMap.baseChange ℚ x' = x := by
    have h1 : γ.toIntLinearMap.baseChange ℚ x' = s.toIntLinearMap.baseChange ℚ
        (((AddEquiv.cast (M := fun n => TauCeti.AlgebraicGeometry.Chow.ChowGroup R.left n) hk).toAddMonoidHom.comp
          (Chow.ChowGroup.flatPullback ℂ p'.left e' (n := k'))).toIntLinearMap.baseChange ℚ x') := by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
      rfl
    rw [h1, ← baseChange_cast hk, hx, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    have h2 : s.toIntLinearMap ∘ₗ (Chow.ChowGroup.flatPullback ℂ p.left e (n := k)).toIntLinearMap =
        LinearMap.id := LinearMap.ext hs
    rw [h2, LinearMap.baseChange_id]
    rfl
  let cX := fun v => ((TopCat.of (ComplexPoint X)).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
        (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * c) (2 * k) (2 * m) h v).hom (rationalFundamentalClass m X)
  let cX' := fun v => ((TopCat.of (ComplexPoint X')).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
        (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * c) (2 * k') (2 * m') h' v).hom (rationalFundamentalClass m' X')
  let pull : (TopCat.of (ComplexPoint X')).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * c) →ₗ[ℚ]
      (TopCat.of (ComplexPoint X)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * c) :=
    (TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap (σ ≫ p'))) (2 * c)).hom
  have key : ∀ z : ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup X'.left (k' : ℤ),
      ∃ v, cX' v = projectiveCycleClass X' (k' : ℤ) z ∧
        cX (pull v) = projectiveCycleClass X (k : ℤ) (γ.toIntLinearMap.baseChange ℚ z) := by
    intro z
    induction z with
    | add a b ha hb =>
      obtain ⟨va, ha1, ha2⟩ := ha
      obtain ⟨vb, hb1, hb2⟩ := hb
      refine ⟨va + vb, ?_, ?_⟩
      · rw [map_add, ← ha1, ← hb1]; simp [cX']
      · rw [map_add, map_add, map_add, ← ha2, ← hb2]; simp [cX]
    | tmul r a =>
      obtain ⟨v', hv1', hv2'⟩ := BettiWeil.exists_cycleClass_eq_and_cap_eq Xs' m' c k' h' a
      obtain ⟨v, hv1, hv2⟩ := BettiWeil.exists_cycleClass_eq_and_cap_eq Xs m c k h (γ a)
      have hpull := BettiWeil.bettiWeil.cycleClassPullback f c
        (chowGroupToCodimension X'.hom k' c (tauCeti_chowEquiv X'.hom k' a))
      have hγa : γ a = s (hk ▸ Chow.ChowGroup.flatPullback ℂ p'.left e' (n := k') a) :=
        congrArg s (cast_apply_eq (A := fun n => TauCeti.AlgebraicGeometry.Chow.ChowGroup R.left n) hk _ a)
      have hvv : v = pull v' := by
        apply BettiWeil.bettiToTw_injective Xs (2 * c) (2 * c) (by push_cast; rfl) c
        rw [← hv1]
        refine Eq.trans ?_ (BettiWeil.bettiToTw_pull f (2 * c) (2 * c) (by push_cast; rfl) c v')
        rw [← hv1', ← hpull]
        rw [hγa]
        exact congrArg _ (hG a)
      refine ⟨r • v', ?_, ?_⟩
      · have : r ⊗ₜ[ℤ] a = r • ((1 : ℚ) ⊗ₜ[ℤ] a) := by rw [TensorProduct.smul_tmul']; simp
        rw [this, map_smul, ← hv2']; simp [cX', Xs']
      · have : (γ.toIntLinearMap.baseChange ℚ) (r ⊗ₜ[ℤ] a) = r • ((1 : ℚ) ⊗ₜ[ℤ] γ a) := by
          rw [TensorProduct.smul_tmul']; simp
        rw [this, map_smul, map_smul, ← hvv, ← hv2]; simp [cX, Xs]
  obtain ⟨v, hv1, hv2⟩ := key x'
  have huv : u = v := cap_rationalFundamentalClass_injective X' m' (2 * c) (2 * k') h' (hu.trans hv1.symm)
  rw [huv, ← hγ]
  exact hv2

end HodgeAtoms
