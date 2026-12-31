module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
public import SymplecticGeometry.Topology.VectorBundle.Complex.ChernClass.ProjectiveSpace
public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.projective_line_coordinates.borel_cone_map
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import TauCeti.AlgebraicTopology.Singular.Contractible

public section

open CategoryTheory AlgebraicTopology

namespace HodgeAtoms

set_option quotPrecheck false in
local notation "H₂" => (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)

/-- On a point, the projection of the finite Borel model to projective space sends the class of a
nonzero vector to the line it spans. -/
theorem finiteModelProjectiveProjection_point_mk (n : ℕ)
    (e : Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)) (y : PUnit.{1}) :
    TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n
        (finiteModelProjectiveProjection PUnit.{1} n (TauCeti.BalancedProduct.mk ℂˣ e y)) =
      Projectivization.mk ℂ e.1 e.2 := by
  refine (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_mk n _).trans ?_
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨((‖WithLp.toLp 2 e.1‖⁻¹ : ℝ) : ℂ), ?_⟩
  rw [TauCeti.coe_normalizeToSphere_apply]
  rfl

/-- Two ways round a commutative square evaluate a pulled-back degree-two class alike. -/
private theorem kronecker_square {A B C D : TopCat.{0}} (f : A ⟶ B) (g : B ⟶ D) (f' : A ⟶ C)
    (g' : C ⟶ D) (h : f ≫ g = f' ≫ g') (a : D.integralCohomology 2) (x : ↑((H₂).obj A)) :
    B.integralKronecker 2 (TopCat.singularCohomologyMap g 2 a) (((H₂).map f).hom x) =
      C.integralKronecker 2 (TopCat.singularCohomologyMap g' 2 a) (((H₂).map f').hom x) := by
  refine (TopCat.integralKronecker_naturality g 2 a _).trans
    (Eq.trans ?_ (TopCat.integralKronecker_naturality g' 2 a _).symm)
  refine congrArg (D.integralKronecker 2 a) ?_
  have h1 := ConcreteCategory.congr_hom ((H₂).map_comp f g) x
  have h2 := ConcreteCategory.congr_hom ((H₂).map_comp f' g') x
  exact h1.symm.trans ((congrArg (fun k => ((H₂).map k).hom x) h).trans h2)

/-- Let `ℂˣ` act on `Y ≅ ℙ¹` by `t • [v₀ : v₁] = [v₀ : t v₁]`, and let `p₀ = [1 : 0]` and
`p∞ = [0 : 1]`. Some integral degree-two class on the second finite Borel model of `Y` takes on the
section at `p₀` the value of the hyperplane class on the projection of the base class, vanishes on
the section at `p∞`, and restricts to the hyperplane class on the fibre. -/
theorem exists_borelLine_hyperplane_class {Y : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (h : Projectivization ℂ (Fin 2 → ℂ) ≃ₜ Y)
    (hact : ∀ (t : ℂˣ) (v : Fin 2 → ℂ) (hv : v ≠ 0)
      (hv' : (![v 0, t * v 1] : Fin 2 → ℂ) ≠ 0),
      t • h (Projectivization.mk ℂ v hv) = h (Projectivization.mk ℂ ![v 0, t * v 1] hv'))
    (hne : ∀ i : Fin 2, (Pi.single i (1 : ℂ) : Fin 2 → ℂ) ≠ 0)
    (f0 fInf : C(PUnit.{1}, Y))
    (h0 : ∀ y, f0 y = h (Projectivization.mk ℂ _ (hne 0)))
    (hInf : ∀ y, fInf y = h (Projectivization.mk ℂ _ (hne 1)))
    (e0 : ∀ (t : ℂˣ) (y : PUnit.{1}), f0 (t • y) = t • f0 y)
    (eInf : ∀ (t : ℂˣ) (y : PUnit.{1}), fInf (t • y) = t • fInf y) :
    ∃ η : (borelApproximation Y 2).integralCohomology 2,
      (∀ σ : ↑((H₂).obj (borelApproximation PUnit.{1} 2)),
        (borelApproximation Y 2).integralKronecker 2 η
            (((H₂).map (borelApproximationMap f0 e0 2)).hom σ) =
          (TopCat.of (Projectivization ℂ (Fin (2 + 1) → ℂ))).integralKronecker 2
            (Projectivization.hyperplaneClass (Fin (2 + 1) → ℂ))
            (((H₂).map (TopCat.ofHom
              ((TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 2).toContinuousMap.comp
                (finiteModelProjectiveProjection PUnit.{1} 2)))).hom σ)) ∧
      (∀ σ : ↑((H₂).obj (borelApproximation PUnit.{1} 2)),
        (borelApproximation Y 2).integralKronecker 2 η
          (((H₂).map (borelApproximationMap fInf eInf 2)).hom σ) = 0) ∧
      ∀ c : ↑((H₂).obj (TopCat.of (Projectivization ℂ (Fin 2 → ℂ)))),
        (borelApproximation Y 2).integralKronecker 2 η
            (((H₂).map (borelFibreInclusion Y 2)).hom
              (((H₂).map (TopCat.ofHom h.toContinuousMap)).hom c)) =
          (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).integralKronecker 2
            (Projectivization.hyperplaneClass (Fin 2 → ℂ)) c := by
  obtain ⟨Φ, hΦ⟩ := exists_borelLine_to_projectiveThreeSpace h hact
  have hmk : ∀ {v w : Fin 4 → ℂ} (hv : v ≠ 0) (hw : w ≠ 0), v = w →
      Projectivization.mk ℂ v hv = Projectivization.mk ℂ w hw := by
    intro v w hv hw hvw
    subst hvw
    rfl
  let ι3 : (Fin (2 + 1) → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
    LinearMap.pi ![LinearMap.proj 0, LinearMap.proj 1, LinearMap.proj 2, 0]
  have hι3 : Function.Injective ι3 := by
    intro v w hvw
    funext j
    match j with
    | 0 => exact congrFun hvw 0
    | 1 => exact congrFun hvw 1
    | 2 => exact congrFun hvw 2
  let ι2 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
    LinearMap.pi ![LinearMap.proj 0, 0, 0, LinearMap.proj 1]
  have hι2 : Function.Injective ι2 := by
    intro v w hvw
    funext j
    match j with
    | 0 => exact congrFun hvw 0
    | 1 => exact congrFun hvw 3
  have hsurj : ∀ x : borelApproximation PUnit.{1} 2,
      ∃ (e : Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)) (y : PUnit.{1}),
        (TauCeti.BalancedProduct.mk ℂˣ e y : borelApproximation PUnit.{1} 2) = x := by
    let E := Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)
    intro x
    obtain ⟨⟨e, y⟩, he⟩ := (isOpenQuotientMap_balancedProductMk (G := ℂˣ)
      (E := E) (A := PUnit.{1})).surjective x
    exact ⟨e, y, he⟩
  refine ⟨TopCat.singularCohomologyMap (TopCat.ofHom Φ) 2
    (Projectivization.hyperplaneClass (Fin 4 → ℂ)), fun σ => ?_, fun σ => ?_, fun c => ?_⟩
  · refine (kronecker_square _ _ (TopCat.ofHom
      ((TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 2).toContinuousMap.comp
        (finiteModelProjectiveProjection PUnit.{1} 2)))
      (TopCat.ofHom (Projectivization.mapContinuousMap ι3 hι3)) ?_ _ σ).trans
      (congrArg (fun a => (TopCat.of (Projectivization ℂ (Fin (2 + 1) → ℂ))).integralKronecker 2 a _)
        (Projectivization.hyperplaneClass_map ι3 hι3))
    apply TopCat.ext
    intro x
    obtain ⟨e, y, rfl⟩ := hsurj x
    have h1 : borelApproximationMap f0 e0 2 (TauCeti.BalancedProduct.mk ℂˣ e y) =
        TauCeti.BalancedProduct.mk ℂˣ e (h (Projectivization.mk ℂ _ (hne 0))) :=
      (borelApproximationMap_mk f0 e0 2 e y).trans (congrArg _ (h0 y))
    refine (congrArg Φ h1).trans ((hΦ e _ (hne 0)).trans ?_)
    refine Eq.trans ?_ (congrArg (Projectivization.mapContinuousMap ι3 hι3)
      (finiteModelProjectiveProjection_point_mk 2 e y)).symm
    refine Eq.trans ?_ (Projectivization.map_mk ι3 hι3 e.1 e.2).symm
    refine hmk _ _ (funext fun j => ?_)
    match j with
    | 0 => exact one_mul _
    | 1 => exact one_mul _
    | 2 => exact one_mul _
    | 3 => rfl
  · have hz : (![0, 0, 0, 1] : Fin 4 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 3)
    have hconst : borelApproximationMap fInf eInf 2 ≫ TopCat.ofHom Φ =
        TopCat.ofHom (ContinuousMap.const _ (Projectivization.mk ℂ _ hz)) := by
      apply TopCat.ext
      intro x
      obtain ⟨e, y, rfl⟩ := hsurj x
      have h1 : borelApproximationMap fInf eInf 2 (TauCeti.BalancedProduct.mk ℂˣ e y) =
          TauCeti.BalancedProduct.mk ℂˣ e (h (Projectivization.mk ℂ _ (hne 1))) :=
        (borelApproximationMap_mk fInf eInf 2 e y).trans (congrArg _ (hInf y))
      refine (congrArg Φ h1).trans ((hΦ e _ (hne 1)).trans ?_)
      refine hmk _ _ (funext fun j => ?_)
      match j with
      | 0 => exact zero_mul _
      | 1 => exact zero_mul _
      | 2 => exact zero_mul _
      | 3 => rfl
    refine (TopCat.integralKronecker_naturality (TopCat.ofHom Φ) 2 _ _).trans ?_
    have h1 := ConcreteCategory.congr_hom ((H₂).map_comp
      (borelApproximationMap fInf eInf 2) (TopCat.ofHom Φ)) σ
    have h2 : (H₂).map (borelApproximationMap fInf eInf 2 ≫ TopCat.ofHom Φ) = 0 := by
      rw [hconst]
      exact TauCeti.singularHomologyFunctor_map_const_eq_zero _ _ two_ne_zero
    have h3 : ((H₂).map (TopCat.ofHom Φ)).hom
        (((H₂).map (borelApproximationMap fInf eInf 2)).hom σ) = 0 :=
      h1.symm.trans (congrArg (fun k => k.hom σ) h2)
    exact (congrArg _ h3).trans (map_zero _)
  · have h1 := ConcreteCategory.congr_hom ((H₂).map_comp
      (TopCat.ofHom h.toContinuousMap) (borelFibreInclusion Y 2)) c
    refine (congrArg _ h1).symm.trans ?_
    refine (kronecker_square _ _ (𝟙 _)
      (TopCat.ofHom (Projectivization.mapContinuousMap ι2 hι2)) ?_ _ c).trans ?_
    · apply TopCat.ext
      intro x
      induction x using Projectivization.ind with
      | h v hv =>
        refine (congrArg Φ (borelFibreInclusion_apply 2 _)).trans ((hΦ _ v hv).trans ?_)
        refine Eq.trans ?_ (Projectivization.map_mk ι2 hι2 v hv).symm
        refine hmk _ _ (funext fun j => ?_)
        match j with
        | 0 => exact mul_one _
        | 1 => exact mul_zero _
        | 2 => exact mul_zero _
        | 3 => rfl
    · have h2 := ConcreteCategory.congr_hom ((H₂).map_id
        (TopCat.of (Projectivization ℂ (Fin 2 → ℂ)))) c
      exact congrArg₂ (fun a b => (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).integralKronecker 2
        a b) (Projectivization.hyperplaneClass_map ι2 hι2) h2

end HodgeAtoms
