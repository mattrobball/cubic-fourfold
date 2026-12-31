module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Support
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Coefficients
import TauCeti.CategoryTheory.Linear.Int
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology

attribute [local instance 2000] ModuleCat.instLinear

namespace HodgeAtoms

set_option quotPrecheck false

/-- The Gysin pushforward along a continuous map `f` of closed oriented manifolds of real
codimension two pulls back to zero along a map `g` whose image is closed and disjoint from
the image of `f`. -/
@[blueprint "betti_gysin_pullback_zero_of_disjoint"]
theorem bettiOrientedGysinPushforward_pullback_eq_zero_of_disjoint
    (nD nY : ℕ) (MD MY MB : Type)
    [TopologicalSpace MD] [T2Space MD] [ChartedSpace (Fin nD → ℝ) MD] [CompactSpace MD]
    [TopologicalSpace MY] [T2Space MY] [ChartedSpace (Fin nY → ℝ) MY] [CompactSpace MY]
    [TopologicalSpace MB]
    (oD : TauCeti.HomologicalOrientation MD (Fin nD → ℝ) nD)
    (oY : TauCeti.HomologicalOrientation MY (Fin nY → ℝ) nY)
    (f' : TopCat.of MD ⟶ TopCat.of MY) (g' : TopCat.of MB ⟶ TopCat.of MY)
    (hnx : nY = nD + 2)
    (hdisj' : Disjoint (Set.range f') (Set.range g'))
    (hclosed' : IsClosed (Set.range g'))
    (k : ℕ) (a' : (TopCat.of MD).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        g' (k + 2)).hom
      (bettiOrientedGysinPushforward ℂ nD nY MD MY oD oY f' k (k + 2) (by omega) a') = 0 := by
  by_cases hkm : k ≤ nD
  · set β := bettiOrientedGysinPushforward ℂ nD nY MD MY oD oY f' k (k + 2) (by omega) a'
    have hcap := bettiDivisorGysin_cap nD nY MD MY oD oY f' hnx k hkm a'
    set V : TopologicalSpace.Opens MY := ⟨(Set.range g')ᶜ, hclosed'.isOpen_compl⟩
    have hsubV : Set.range f' ⊆ (V : Set MY) := Set.subset_compl_iff_disjoint_right.2 hdisj'
    let fV : TopCat.of MD ⟶ TopCat.of V :=
      TopCat.ofHom ⟨fun x => ⟨f' x, hsubV ⟨x, rfl⟩⟩, f'.hom.continuous.subtype_mk _⟩
    let iV : TopCat.of V ⟶ TopCat.of MY := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
    have hfac : fV ≫ iV = f' := by ext x; rfl
    let L : ModuleCat.{0} ℤ := (ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj (𝟙_ (ModuleCat ℂ))
    let resC := (TopCat.of MY).restrictScalarsCohomologyMap
      (Int.castRingHom ℂ) (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) (k + 2)
    let resHY := (TopCat.of MY).restrictScalarsHomologyMap (Int.castRingHom ℂ) (𝟙 _) (nD - k)
    let resHV := (TopCat.of V).restrictScalarsHomologyMap (Int.castRingHom ℂ) (𝟙 _) (nD - k)
    have hvanMod :
        ∀ (_ : Linear ℤ (ModuleCat.{0} ℤ)) [MonoidalLinear ℤ (ModuleCat.{0} ℤ)],
        ∀ (βZ : (TopCat.of MY).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L (k + 2)),
          (((TopCat.of MY).singularCap ℤ (ρ_ _).inv (ρ_ L).hom
              (k + 2) (nD - k) nY (by omega) βZ).hom
            (oY.fundamentalClass (Module.finrank_fin_fun ℝ))) ∈
            Set.range (((singularHomologyFunctor (ModuleCat.{0} ℤ) (nD - k)).obj L).map iV).hom →
          (TopCat.singularCohomologyMap g' (k + 2)).hom βZ = 0 := by
      intro hLin _ βZ hmem
      obtain rfl := Subsingleton.elim hLin Linear.preadditiveIntLinear
      let : Linear ℤ (ModuleCat.{0} ℤ) := Linear.preadditiveIntLinear
      have hcapEq := TopCat.singularCapAddHom_apply ℤ (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv
        (ρ_ L).hom (TopCat.of MY) (show (k + 2) + (nD - k) = nY by omega)
        (oY.fundamentalClass (Module.finrank_fin_fun ℝ)) βZ
      have hmem' :
          (TopCat.of MY).singularCapAddHom ℤ (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv (ρ_ L).hom
              (show (k + 2) + (nD - k) = nY by omega)
              (oY.fundamentalClass (Module.finrank_fin_fun ℝ)) βZ ∈
            Set.range (((singularHomologyFunctor (ModuleCat.{0} ℤ) (nD - k)).obj L).map iV).hom :=
        hcapEq.symm ▸ hmem
      exact oY.singularCohomologyMap_eq_zero_of_singularCapAddHom_mem_range
        (Module.finrank_fin_fun ℝ) L (show (k + 2) + (nD - k) = nY by omega)
        V βZ hmem' g' (by exact disjoint_compl_right)
    have hvan : (TopCat.singularCohomologyMap g' (k + 2)).hom (resC.hom β) = 0 := by
      refine hvanMod ModuleCat.instLinear (resC.hom β) ?_
      let yVℂ := AlgebraicTopology.Singular.homologyMap ℂ (nD - k) fV
        ((complexCoefficientCap (TopCat.of MD) k (nD - k) nD (Nat.add_sub_cancel' hkm) a').hom
          (coefficientFundamentalClass ℂ nD MD oD))
      obtain ⟨yV, hyV⟩ := (ConcreteCategory.bijective_of_isIso resHV).2 yVℂ
      refine ⟨yV, ?_⟩
      apply (ConcreteCategory.bijective_of_isIso resHY).1
      have hnat := ConcreteCategory.congr_hom
        (TopCat.restrictScalarsHomologyMap_naturality (Int.castRingHom ℂ) (𝟙 _) iV (nD - k)) yV
      have hcomp := ConcreteCategory.congr_hom
        ((TopCat.of MY).restrictScalarsHomologyMap_comp_map_singularCap
          (Int.castRingHom ℂ) (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ))
          (k + 2) (nD - k) nY (by omega) β)
        (oY.fundamentalClass (Module.finrank_fin_fun ℝ))
      have hL : resHY.hom ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (nD - k)).obj L).map iV).hom yV) =
          AlgebraicTopology.Singular.homologyMap ℂ (nD - k) iV yVℂ := by
        have h1 := hnat
        dsimp only [resHY, resHV, L] at h1 ⊢
        exact h1.trans (congrArg _ hyV)
      have hR : resHY.hom (((TopCat.of MY).singularCap ℤ (ρ_ _).inv (ρ_ L).hom
            (k + 2) (nD - k) nY (by omega) (resC.hom β)).hom
          (oY.fundamentalClass (Module.finrank_fin_fun ℝ))) =
          (complexCoefficientCap (TopCat.of MY) (k + 2) (nD - k) nY (by omega) β).hom
            (coefficientFundamentalClass ℂ nY MY oY) := by
        have hfco : coefficientFundamentalClass ℂ nY MY oY =
            oY.fundamentalClassOver (Module.finrank_fin_fun ℝ) ℂ := rfl
        rw [hfco, TauCeti.HomologicalOrientation.fundamentalClassOver_def]
        have hcomp' := hcomp.symm
        dsimp only [complexCoefficientCap, resC, resHY, L] at hcomp' ⊢
        exact hcomp'
      change resHY.hom _ = resHY.hom _
      rw [hL, hR, ← hcap, ← hfac]
      change (((singularHomologyFunctor (ModuleCat ℂ) (nD - k)).obj (ModuleCat.of ℂ ℂ)).map iV).hom
          ((((singularHomologyFunctor (ModuleCat ℂ) (nD - k)).obj (ModuleCat.of ℂ ℂ)).map fV).hom _) =
        (((singularHomologyFunctor (ModuleCat ℂ) (nD - k)).obj (ModuleCat.of ℂ ℂ)).map (fV ≫ iV)).hom _
      rw [Functor.map_comp]
      rfl
    have hnatC := ConcreteCategory.congr_hom
      (TopCat.restrictScalarsCohomologyMap_naturality (Int.castRingHom ℂ)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) g' (k + 2)) β
    have hzeroC :
        ((TopCat.of MB).restrictScalarsCohomologyMap
          (Int.castRingHom ℂ) (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) (k + 2)).hom
          ((TopCat.singularCohomologyMap g' (k + 2)).hom β) = 0 :=
      hnatC.trans hvan
    have hinj := (ConcreteCategory.bijective_of_isIso
      ((TopCat.of MB).restrictScalarsCohomologyMap
        (Int.castRingHom ℂ) (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) (k + 2))).1
    exact hinj (hzeroC.trans (map_zero _).symm)
  · have h0 := bettiDivisorGysin_eq_zero nD nY MD MY oD oY f' hnx k (Nat.lt_of_not_ge hkm)
    rw [h0]
    simp

/-- The finite Borel approximations of a compact space with a continuous action of `ℂˣ` are
compact. -/
@[blueprint "compact_space_borel_approximation"]
theorem compactSpace_borelApproximation (B : Type) [TopologicalSpace B] [CompactSpace B]
    [MulAction ℂˣ B] [ContinuousSMul ℂˣ B] (s : ℕ) :
    CompactSpace (borelApproximation B s) := by
  letI : MulAction ℂˣ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) :=
    SubMulAction.mulAction _
  letI : MulAction ℂˣ ((Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × B) := Prod.mulAction
  change CompactSpace (_root_.Quotient (MulAction.orbitRel ℂˣ
    ((Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × B)))
  let Sph := Metric.sphere (0 : Fin (s + 1) → ℂ) 1
  let inclSph : Sph × B → (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × B :=
    fun p =>
      (⟨p.1.1, by
        intro hp
        have hs : (0 : Fin (s + 1) → ℂ) ∈ Sph := by
          simpa [hp] using p.1.property
        have h01 : (0 : ℝ) = 1 := by simpa [Sph, dist_self] using hs
        exact zero_ne_one h01⟩, p.2)
  have hinclSph : Continuous inclSph := by
    have hfst : Continuous fun p : Sph × B =>
        (⟨p.1.1, by
          intro hp
          have hs : (0 : Fin (s + 1) → ℂ) ∈ Sph := by
            simpa [hp] using p.1.property
          have h01 : (0 : ℝ) = 1 := by simpa [Sph, dist_self] using hs
          exact zero_ne_one h01⟩ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) := by
      refine (Topology.IsInducing.subtypeVal.continuous_iff).2 ?_
      have hval : Continuous fun p : Sph × B => (p.1.1 : Fin (s + 1) → ℂ) :=
        continuous_subtype_val.comp continuous_fst
      exact hval
    exact hfst.prodMk continuous_snd
  let K : Set ((Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × B) := inclSph '' Set.univ
  have hK : IsCompact K := by
    have : CompactSpace Sph := by infer_instance
    letI : CompactSpace Sph := this
    change IsCompact (inclSph '' Set.univ)
    exact isCompact_univ.image hinclSph
  have hKG : ∀ x : (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × B,
      ∃ t : ℂˣ, (t • x.1, t • x.2) ∈ K := by
    rintro ⟨v, y⟩
    let r : ℝ := ‖(v : Fin (s + 1) → ℂ)‖
    have hr : 0 < r := by
      dsimp [r]
      exact norm_pos_iff.mpr v.property
    let t : ℂˣ := Units.mk0 ((r⁻¹ : ℝ) : ℂ) (by
      exact_mod_cast (inv_ne_zero (ne_of_gt hr)))
    have htv : (t : ℂ) = ((r⁻¹ : ℝ) : ℂ) := rfl
    have htnorm : ‖(t : ℂ)‖ = r⁻¹ := by
      rw [htv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    have hnorm : ‖((t • v : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) :
        Fin (s + 1) → ℂ)‖ = 1 := by
      change ‖(t : ℂ) • (v : Fin (s + 1) → ℂ)‖ = 1
      rw [norm_smul, htnorm]
      dsimp [r]
      exact inv_mul_cancel₀ (ne_of_gt hr)
    refine ⟨t, ?_⟩
    change (t • v, t • y) ∈ inclSph '' Set.univ
    refine ⟨(⟨(t • v : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)), ?_⟩,
      t • y), Set.mem_univ _, ?_⟩
    · change dist ((t • v : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) :
          Fin (s + 1) → ℂ) 0 = 1
      rw [dist_zero_right]
      exact hnorm
    · rfl
  exact TauCeti.MulAction.compactSpace_orbitRelQuotient_of_isCompact hK hKG

/-- The equivariant complex Gysin pushforward along `j : D → W` restricts to zero along an
equivariant map from a compact space `B` whose image is disjoint from the image of `j`. -/
@[blueprint "equivariant_complex_gysin_restriction_zero_of_disjoint"]
theorem equivariantComplexGysinPushforward_restriction_eq_zero_of_disjoint
    {D W B : Type} [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace W] [MulAction ℂˣ W] [ContinuousSMul ℂˣ W]
    [TopologicalSpace B] [CompactSpace B] [MulAction ℂˣ B] [ContinuousSMul ℂˣ B]
    (k n : ℕ)
    [T2Space (borelApproximation D (k + 2))]
    [ChartedSpace (Fin (2 * n) → ℝ) (borelApproximation D (k + 2))]
    [CompactSpace (borelApproximation D (k + 2))]
    [T2Space (borelApproximation W (k + 2))]
    [ChartedSpace (Fin (2 * (n + 1)) → ℝ) (borelApproximation W (k + 2))]
    [CompactSpace (borelApproximation W (k + 2))]
    (oD : TauCeti.HomologicalOrientation (borelApproximation D (k + 2)) (Fin (2 * n) → ℝ) (2 * n))
    (oW : TauCeti.HomologicalOrientation (borelApproximation W (k + 2))
      (Fin (2 * (n + 1)) → ℝ) (2 * (n + 1)))
    (j : C(D, W)) (hj : ∀ (t : ℂˣ) (x : D), j (t • x) = t • j x)
    (hstable : Function.Bijective
      (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k).map
        (finiteModelInclusion D k (k + 2) (by omega)).op).hom))
    (g : C(B, W)) (hg : ∀ (t : ℂˣ) (b : B), g (t • b) = t • g b)
    (hdisj : Disjoint (Set.range j) (Set.range g))
    (α : borelCohomology (ModuleCat.of ℂ ℂ) D k) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelApproximationMap g hg (k + 2)) (k + 2)).hom
      ((equivariantComplexGysinPushforward k n oD oW j hj hstable).hom α) = 0 := by
  have hdisjStage : Disjoint (Set.range (borelApproximationMap j hj (k + 2)))
      (Set.range (borelApproximationMap g hg (k + 2))) := by
    rw [Set.disjoint_left]
    rintro y ⟨x₁, rfl⟩ ⟨x₂, hx₂⟩
    refine Quotient.inductionOn x₁ (fun ⟨e₁, u₁⟩ => ?_) hx₂
    refine Quotient.inductionOn x₂ (fun ⟨e₂, u₂⟩ => ?_)
    intro heq
    rw [borelApproximationMap_mk, borelApproximationMap_mk] at heq
    rcases Quotient.exact heq with ⟨t, ht⟩
    have h2 : t • j u₁ = g u₂ := congrArg Prod.snd ht
    rw [← hj] at h2
    exact Set.disjoint_left.1 hdisj ⟨t • u₁, rfl⟩ ⟨u₂, h2.symm⟩
  have hclosed : IsClosed (Set.range (borelApproximationMap g hg (k + 2))) := by
    haveI := compactSpace_borelApproximation B (k + 2)
    exact (isCompact_range (borelApproximationMap g hg (k + 2)).hom.continuous).isClosed
  rw [equivariantComplexGysinPushforward_apply]
  exact bettiOrientedGysinPushforward_pullback_eq_zero_of_disjoint _ _ _ _ _ oD oW _ _
    (by omega) hdisjStage hclosed k _

end HodgeAtoms
