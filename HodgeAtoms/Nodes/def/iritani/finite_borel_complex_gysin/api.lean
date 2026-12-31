module

public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
import all HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1_zero
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.cap_general
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.zero_general
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.transport
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.Immersion.NormalSpace.Basic
public import Mathlib.Geometry.Manifold.Immersion
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Support
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Coefficients
import TauCeti.CategoryTheory.Linear.Int
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology
open scoped Manifold ContDiff

attribute [local instance 2000] ModuleCat.instLinear

namespace HodgeAtoms

/-- The codimension-one equivariant Gysin pushforward along an equivariant map `f : D → Y`
pulls back to zero along any equivariant map `g : B → Y` whose image is disjoint from `f` and
closed on every finite Borel stage. -/
theorem finiteBorelComplexGysin_pullback_eq_zero_of_disjoint
    {D B Y : Type} [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace B] [MulAction ℂˣ B] [ContinuousSMul ℂˣ B]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (d : ℕ) [ChartedSpace (Fin d → ℂ) D] [ChartedSpace (Fin (d + 1) → ℂ) Y]
    (f : C(D, Y)) (hf : ∀ (t : ℂˣ) (x : D), f (t • x) = t • f x)
    (hD : BorelStageComplexManifolds D d) (hY : BorelStageComplexManifolds Y (d + 1))
    (g : C(B, Y)) (hg : ∀ (t : ℂˣ) (b : B), g (t • b) = t • g b)
    (hdisj : Disjoint (Set.range f) (Set.range g))
    (hclosed : ∀ s, IsClosed (Set.range (borelApproximationMap g hg s)))
    (α : BorelCohomologyRing D ℂ) :
    borelCohomologyRingPullback (R := ℂ) g hg
      (finiteBorelComplexGysin (R := ℂ) d (d + 1) (Nat.le_succ d) f hf hD hY α) = 0 := by
  have hManifold :
      ∀ (nD nY : ℕ) (MD MY MB : Type)
        [TopologicalSpace MD] [T2Space MD] [ChartedSpace (Fin nD → ℝ) MD] [CompactSpace MD]
        [TopologicalSpace MY] [T2Space MY] [ChartedSpace (Fin nY → ℝ) MY] [CompactSpace MY]
        [TopologicalSpace MB]
        (oD : TauCeti.HomologicalOrientation MD (Fin nD → ℝ) nD)
        (oY : TauCeti.HomologicalOrientation MY (Fin nY → ℝ) nY)
        (f' : TopCat.of MD ⟶ TopCat.of MY) (g' : TopCat.of MB ⟶ TopCat.of MY)
        (hnx : nY = nD + 2)
        (_hdisj' : Disjoint (Set.range f') (Set.range g'))
        (_hclosed' : IsClosed (Set.range g'))
        (k : ℕ) (a' : (TopCat.of MD).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k),
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) g' (k + 2)).hom
          (bettiOrientedGysinPushforward ℂ nD nY MD MY oD oY f' k (k + 2) (by omega) a') = 0 := by
    intro nD nY MD MY MB _ _ _ _ _ _ _ _ _ oD oY f' g' hnx hdisj' hclosed' k a'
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
  induction α using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | of k a =>
    unfold finiteBorelComplexGysin
    rw [← DirectSum.lof_eq_of ℂ, DirectSum.toModule_lof]
    change borelCohomologyRingPullback (R := ℂ) g hg (DirectSum.of _ _ _) = 0
    rw [← DirectSum.lof_eq_of ℂ, borelCohomologyRingPullback_apply_of]
    have hstep : ∀ (s : ℕ) (_hs : s = k + 2) (hks : k ≤ s) (_hsum : k + 2 * (d + 1 + s - (d + s)) = s),
        letI := (hD s).choose
        letI := (hD s).choose_spec.choose
        letI := (hD s).choose_spec.choose_spec.choose
        letI := (hD s).choose_spec.choose_spec.choose_spec.1
        letI := (hY s).choose
        letI := (hY s).choose_spec.choose
        letI := (hY s).choose_spec.choose_spec.choose
        letI := (hY s).choose_spec.choose_spec.choose_spec.1
        let oD := complexChartTauOrientation (d + s) (borelApproximation D s)
        let oY := complexChartTauOrientation (d + 1 + s) (borelApproximation Y s)
        letI := oD.choose
        letI := oY.choose
        (borelRestriction (ModuleCat.of ℂ ℂ) g hg s).hom
          ((bettiOrientedGysinPushforward ℂ (2 * (d + s)) (2 * (d + 1 + s))
            (borelApproximation D s) (borelApproximation Y s)
            oD.choose_spec.choose oY.choose_spec.choose
            (borelApproximationMap f hf s) k s (by omega))
            ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D k s hks).symm a)) = 0 := by
      rintro s rfl hks _
      dsimp only
      let := (hD (k + 2)).choose
      let := (hD (k + 2)).choose_spec.choose
      let := (hD (k + 2)).choose_spec.choose_spec.choose
      let := (hD (k + 2)).choose_spec.choose_spec.choose_spec.1
      let := (hY (k + 2)).choose
      let := (hY (k + 2)).choose_spec.choose
      let := (hY (k + 2)).choose_spec.choose_spec.choose
      let := (hY (k + 2)).choose_spec.choose_spec.choose_spec.1
      let oD := complexChartTauOrientation (d + (k + 2)) (borelApproximation D (k + 2))
      let oY := complexChartTauOrientation (d + 1 + (k + 2)) (borelApproximation Y (k + 2))
      have hdisjStage : Disjoint (Set.range (borelApproximationMap f hf (k + 2)))
          (Set.range (borelApproximationMap g hg (k + 2))) := by
        rw [Set.disjoint_left]
        rintro y ⟨x₁, rfl⟩ ⟨x₂, hx₂⟩
        refine Quotient.inductionOn x₁ (fun ⟨e₁, u₁⟩ => ?_) hx₂
        refine Quotient.inductionOn x₂ (fun ⟨e₂, u₂⟩ => ?_)
        intro heq
        rw [borelApproximationMap_mk, borelApproximationMap_mk] at heq
        rcases Quotient.exact heq with ⟨t, ht⟩
        have h2 : t • f u₁ = g u₂ := congrArg Prod.snd ht
        rw [← hf] at h2
        exact Set.disjoint_left.1 hdisj ⟨t • u₁, rfl⟩ ⟨u₂, h2.symm⟩
      exact @hManifold (2 * (d + (k + 2))) (2 * (d + 1 + (k + 2)))
        (borelApproximation D (k + 2)) (borelApproximation Y (k + 2)) (borelApproximation B (k + 2))
        inferInstance (hD (k + 2)).choose oD.choose (hD (k + 2)).choose_spec.choose
        inferInstance (hY (k + 2)).choose oY.choose (hY (k + 2)).choose_spec.choose
        inferInstance
        oD.choose_spec.choose oY.choose_spec.choose
        (borelApproximationMap f hf (k + 2)) (borelApproximationMap g hg (k + 2))
        (by omega) hdisjStage (hclosed (k + 2)) k
        ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D k (k + 2) hks).symm a)
    have hzero := hstep (k + 2 * (d + 1 - d)) (by omega) (Nat.le_add_right _ _) (by omega)
    dsimp only at hzero
    exact (congrArg (DirectSum.lof ℂ ℕ _ _) hzero).trans (map_zero _)

/-- The equivariant Gysin pushforward along an equivariant map `f : D → Y` of
arbitrary complex codimension `e − d` pulls back to zero along any equivariant
map `g : B → Y` whose image is disjoint from `f` and closed on every finite
Borel stage. -/
@[blueprint "finite_borel_complex_gysin_disjoint_general"]
theorem finiteBorelComplexGysin_pullback_eq_zero_of_disjoint_general
    {D B Y : Type} [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace B] [MulAction ℂˣ B] [ContinuousSMul ℂˣ B]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (d e : ℕ) (hle : d ≤ e) [ChartedSpace (Fin d → ℂ) D] [ChartedSpace (Fin e → ℂ) Y]
    (f : C(D, Y)) (hf : ∀ (t : ℂˣ) (x : D), f (t • x) = t • f x)
    (hD : BorelStageComplexManifolds D d) (hY : BorelStageComplexManifolds Y e)
    (g : C(B, Y)) (hg : ∀ (t : ℂˣ) (b : B), g (t • b) = t • g b)
    (hdisj : Disjoint (Set.range f) (Set.range g))
    (hclosed : ∀ s, IsClosed (Set.range (borelApproximationMap g hg s)))
    (α : BorelCohomologyRing D ℂ) :
    borelCohomologyRingPullback (R := ℂ) g hg
      (finiteBorelComplexGysin (R := ℂ) d e hle f hf hD hY α) = 0 := by
  have hManifold :
      ∀ (c : ℕ) (nD nY : ℕ) (MD MY MB : Type)
        [TopologicalSpace MD] [T2Space MD] [ChartedSpace (Fin nD → ℝ) MD] [CompactSpace MD]
        [TopologicalSpace MY] [T2Space MY] [ChartedSpace (Fin nY → ℝ) MY] [CompactSpace MY]
        [TopologicalSpace MB]
        (oD : TauCeti.HomologicalOrientation MD (Fin nD → ℝ) nD)
        (oY : TauCeti.HomologicalOrientation MY (Fin nY → ℝ) nY)
        (f' : TopCat.of MD ⟶ TopCat.of MY) (g' : TopCat.of MB ⟶ TopCat.of MY)
        (hnx : nY = nD + 2 * c)
        (_hdisj' : Disjoint (Set.range f') (Set.range g'))
        (_hclosed' : IsClosed (Set.range g'))
        (k : ℕ) (a' : (TopCat.of MD).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k),
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) g' (k + 2 * c)).hom
          (bettiOrientedGysinPushforward ℂ nD nY MD MY oD oY f' k (k + 2 * c) (by omega) a') = 0 := by
    intro c nD nY MD MY MB _ _ _ _ _ _ _ _ _ oD oY f' g' hnx _hdisj' _hclosed' k a'
    by_cases hkm : k ≤ nD
    · set β := bettiOrientedGysinPushforward ℂ nD nY MD MY oD oY f' k (k + 2 * c) (by omega) a'
      have hcap := bettiOrientedGysin_cap nD nY MD MY oD oY f' k (k + 2 * c) (by omega) hkm a'
      set V : TopologicalSpace.Opens MY := ⟨(Set.range g')ᶜ, _hclosed'.isOpen_compl⟩
      have hsubV : Set.range f' ⊆ (V : Set MY) := Set.subset_compl_iff_disjoint_right.2 _hdisj'
      let fV : TopCat.of MD ⟶ TopCat.of V :=
        TopCat.ofHom ⟨fun x => ⟨f' x, hsubV ⟨x, rfl⟩⟩, f'.hom.continuous.subtype_mk _⟩
      let iV : TopCat.of V ⟶ TopCat.of MY := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
      have hfac : fV ≫ iV = f' := by ext x; rfl
      let L : ModuleCat.{0} ℤ := (ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj (𝟙_ (ModuleCat ℂ))
      let resC := (TopCat.of MY).restrictScalarsCohomologyMap
        (Int.castRingHom ℂ) (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) (k + 2 * c)
      let resHY := (TopCat.of MY).restrictScalarsHomologyMap (Int.castRingHom ℂ) (𝟙 _) (nD - k)
      let resHV := (TopCat.of V).restrictScalarsHomologyMap (Int.castRingHom ℂ) (𝟙 _) (nD - k)
      have hvanMod :
          ∀ (_ : Linear ℤ (ModuleCat.{0} ℤ)) [MonoidalLinear ℤ (ModuleCat.{0} ℤ)],
          ∀ (βZ : (TopCat.of MY).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L (k + 2 * c)),
            (((TopCat.of MY).singularCap ℤ (ρ_ _).inv (ρ_ L).hom
                (k + 2 * c) (nD - k) nY (by omega) βZ).hom
              (oY.fundamentalClass (Module.finrank_fin_fun ℝ))) ∈
              Set.range (((singularHomologyFunctor (ModuleCat.{0} ℤ) (nD - k)).obj L).map iV).hom →
            (TopCat.singularCohomologyMap g' (k + 2 * c)).hom βZ = 0 := by
        intro hLin _ βZ hmem
        obtain rfl := Subsingleton.elim hLin Linear.preadditiveIntLinear
        let : Linear ℤ (ModuleCat.{0} ℤ) := Linear.preadditiveIntLinear
        have hcapEq := TopCat.singularCapAddHom_apply ℤ (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv
          (ρ_ L).hom (TopCat.of MY) (show (k + 2 * c) + (nD - k) = nY by omega)
          (oY.fundamentalClass (Module.finrank_fin_fun ℝ)) βZ
        have hmem' :
            (TopCat.of MY).singularCapAddHom ℤ (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv (ρ_ L).hom
                (show (k + 2 * c) + (nD - k) = nY by omega)
                (oY.fundamentalClass (Module.finrank_fin_fun ℝ)) βZ ∈
              Set.range (((singularHomologyFunctor (ModuleCat.{0} ℤ) (nD - k)).obj L).map iV).hom :=
          hcapEq.symm ▸ hmem
        exact oY.singularCohomologyMap_eq_zero_of_singularCapAddHom_mem_range
          (Module.finrank_fin_fun ℝ) L (show (k + 2 * c) + (nD - k) = nY by omega)
          V βZ hmem' g' (by exact disjoint_compl_right)
      have hvan : (TopCat.singularCohomologyMap g' (k + 2 * c)).hom (resC.hom β) = 0 := by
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
            (k + 2 * c) (nD - k) nY (by omega) β)
          (oY.fundamentalClass (Module.finrank_fin_fun ℝ))
        have hL : resHY.hom ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (nD - k)).obj L).map iV).hom yV) =
            AlgebraicTopology.Singular.homologyMap ℂ (nD - k) iV yVℂ := by
          have h1 := hnat
          dsimp only [resHY, resHV, L] at h1 ⊢
          exact h1.trans (congrArg _ hyV)
        have hR : resHY.hom (((TopCat.of MY).singularCap ℤ (ρ_ _).inv (ρ_ L).hom
              (k + 2 * c) (nD - k) nY (by omega) (resC.hom β)).hom
            (oY.fundamentalClass (Module.finrank_fin_fun ℝ))) =
            (complexCoefficientCap (TopCat.of MY) (k + 2 * c) (nD - k) nY (by omega) β).hom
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
          (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) g' (k + 2 * c)) β
      have hzeroC :
          ((TopCat.of MB).restrictScalarsCohomologyMap
            (Int.castRingHom ℂ) (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) (k + 2 * c)).hom
            ((TopCat.singularCohomologyMap g' (k + 2 * c)).hom β) = 0 :=
        hnatC.trans hvan
      have hinj := (ConcreteCategory.bijective_of_isIso
        ((TopCat.of MB).restrictScalarsCohomologyMap
          (Int.castRingHom ℂ) (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) (k + 2 * c))).1
      exact hinj (hzeroC.trans (map_zero _).symm)
    · have h0 := bettiOrientedGysinPushforward_eq_zero_of_lt nD nY MD MY oD oY f' k (k + 2 * c)
        (by omega) (Nat.lt_of_not_ge hkm)
      rw [h0]
      simp
  induction α using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | of k a =>
    unfold finiteBorelComplexGysin
    rw [← DirectSum.lof_eq_of ℂ, DirectSum.toModule_lof]
    change borelCohomologyRingPullback (R := ℂ) g hg (DirectSum.of _ _ _) = 0
    rw [← DirectSum.lof_eq_of ℂ, borelCohomologyRingPullback_apply_of]
    have hstep : ∀ (s : ℕ) (_hs : s = k + 2 * (e - d)) (hks : k ≤ s) (_hsum : k + 2 * (e + s - (d + s)) = s),
        letI := (hD s).choose
        letI := (hD s).choose_spec.choose
        letI := (hD s).choose_spec.choose_spec.choose
        letI := (hD s).choose_spec.choose_spec.choose_spec.1
        letI := (hY s).choose
        letI := (hY s).choose_spec.choose
        letI := (hY s).choose_spec.choose_spec.choose
        letI := (hY s).choose_spec.choose_spec.choose_spec.1
        let oD := complexChartTauOrientation (d + s) (borelApproximation D s)
        let oY := complexChartTauOrientation (e + s) (borelApproximation Y s)
        letI := oD.choose
        letI := oY.choose
        (borelRestriction (ModuleCat.of ℂ ℂ) g hg s).hom
          ((bettiOrientedGysinPushforward ℂ (2 * (d + s)) (2 * (e + s))
            (borelApproximation D s) (borelApproximation Y s)
            oD.choose_spec.choose oY.choose_spec.choose
            (borelApproximationMap f hf s) k s (by omega))
            ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D k s hks).symm a)) = 0 := by
      rintro s rfl hks _
      dsimp only
      let := (hD (k + 2 * (e - d))).choose
      let := (hD (k + 2 * (e - d))).choose_spec.choose
      let := (hD (k + 2 * (e - d))).choose_spec.choose_spec.choose
      let := (hD (k + 2 * (e - d))).choose_spec.choose_spec.choose_spec.1
      let := (hY (k + 2 * (e - d))).choose
      let := (hY (k + 2 * (e - d))).choose_spec.choose
      let := (hY (k + 2 * (e - d))).choose_spec.choose_spec.choose
      let := (hY (k + 2 * (e - d))).choose_spec.choose_spec.choose_spec.1
      let oD := complexChartTauOrientation (d + (k + 2 * (e - d))) (borelApproximation D (k + 2 * (e - d)))
      let oY := complexChartTauOrientation (e + (k + 2 * (e - d))) (borelApproximation Y (k + 2 * (e - d)))
      have hdisjStage : Disjoint (Set.range (borelApproximationMap f hf (k + 2 * (e - d))))
          (Set.range (borelApproximationMap g hg (k + 2 * (e - d)))) := by
        rw [Set.disjoint_left]
        rintro y ⟨x₁, rfl⟩ ⟨x₂, hx₂⟩
        refine Quotient.inductionOn x₁ (fun ⟨e₁, u₁⟩ => ?_) hx₂
        refine Quotient.inductionOn x₂ (fun ⟨e₂, u₂⟩ => ?_)
        intro heq
        rw [borelApproximationMap_mk, borelApproximationMap_mk] at heq
        rcases Quotient.exact heq with ⟨t, ht⟩
        have h2 : t • f u₁ = g u₂ := congrArg Prod.snd ht
        rw [← hf] at h2
        exact Set.disjoint_left.1 hdisj ⟨t • u₁, rfl⟩ ⟨u₂, h2.symm⟩
      exact @hManifold (e - d) (2 * (d + (k + 2 * (e - d)))) (2 * (e + (k + 2 * (e - d))))
        (borelApproximation D (k + 2 * (e - d))) (borelApproximation Y (k + 2 * (e - d))) (borelApproximation B (k + 2 * (e - d)))
        inferInstance (hD (k + 2 * (e - d))).choose oD.choose (hD (k + 2 * (e - d))).choose_spec.choose
        inferInstance (hY (k + 2 * (e - d))).choose oY.choose (hY (k + 2 * (e - d))).choose_spec.choose
        inferInstance
        oD.choose_spec.choose oY.choose_spec.choose
        (borelApproximationMap f hf (k + 2 * (e - d))) (borelApproximationMap g hg (k + 2 * (e - d)))
        (by omega) hdisjStage (hclosed (k + 2 * (e - d))) k
        ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D k (k + 2 * (e - d)) hks).symm a)
    have hzero := hstep (k + 2 * (e - d)) rfl (Nat.le_add_right _ _) (by omega)
    dsimp only at hzero
    exact (congrArg (DirectSum.lof ℂ ℕ _ _) hzero).trans (map_zero _)
/-- The finite Borel complex Gysin pushforward of `1` along a codimension-one equivariant map:
for the stage `s = 2 * (d + 1 - d)` singled out by the definition in degree zero, it is the
stage-`s` Betti oriented Gysin pushforward, for the complex-chart orientations and stage charts
chosen in the stage structures at stage `s`, of the stage-`s` lift of the degree-zero Borel
unit class. -/
theorem finiteBorelComplexGysin_one_apply_of_stage
    {D Y : Type} [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (d : ℕ) [ChartedSpace (Fin d → ℂ) D] [ChartedSpace (Fin (d + 1) → ℂ) Y]
    (f : C(D, Y)) (hf : ∀ (t : ℂˣ) (x : D), f (t • x) = t • f x)
    (hD : BorelStageComplexManifolds D d) (hY : BorelStageComplexManifolds Y (d + 1))
    (s : ℕ) (hs : s = 0 + 2 * (d + 1 - d)) :
    finiteBorelComplexGysin (R := ℂ) d (d + 1) (Nat.le_succ d) f hf hD hY 1 =
      letI := (hD s).choose
      letI := (hD s).choose_spec.choose
      letI := (hD s).choose_spec.choose_spec.choose
      letI := (hD s).choose_spec.choose_spec.choose_spec.1
      letI := (hY s).choose
      letI := (hY s).choose_spec.choose
      letI := (hY s).choose_spec.choose_spec.choose
      letI := (hY s).choose_spec.choose_spec.choose_spec.1
      letI := (complexChartTauOrientation (d + s) (borelApproximation D s)).choose
      letI := (complexChartTauOrientation (d + 1 + s) (borelApproximation Y s)).choose
      DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) s
        (bettiOrientedGysinPushforward ℂ (2 * (d + s)) (2 * (d + 1 + s))
          (borelApproximation D s) (borelApproximation Y s)
          (complexChartTauOrientation (d + s) (borelApproximation D s)).choose_spec.choose
          (complexChartTauOrientation (d + 1 + s) (borelApproximation Y s)).choose_spec.choose
          (borelApproximationMap f hf s) 0 s (by omega)
          ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D 0 s (by omega)).symm
            (DirectSum.component ℂ ℕ
              (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) D k : Type)) 0
              (1 : BorelCohomologyRing D ℂ)))) := by
  subst hs
  have h1 : (1 : BorelCohomologyRing D ℂ) =
      DirectSum.lof ℂ ℕ (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) D k : Type)) 0
        (DirectSum.component ℂ ℕ
          (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) D k : Type)) 0
          (1 : BorelCohomologyRing D ℂ)) := by
    rw [DirectSum.lof_eq_of, ← DirectSum.of_zero_one]
    congr 1
  unfold finiteBorelComplexGysin
  conv_lhs => rw [h1]
  rw [DirectSum.toModule_lof]
  letI := (hD (0 + 2 * (d + 1 - d))).choose
  letI := (hD (0 + 2 * (d + 1 - d))).choose_spec.choose
  letI := (hD (0 + 2 * (d + 1 - d))).choose_spec.choose_spec.choose
  letI := (hD (0 + 2 * (d + 1 - d))).choose_spec.choose_spec.choose_spec.1
  letI := (hY (0 + 2 * (d + 1 - d))).choose
  letI := (hY (0 + 2 * (d + 1 - d))).choose_spec.choose
  letI := (hY (0 + 2 * (d + 1 - d))).choose_spec.choose_spec.choose
  letI := (hY (0 + 2 * (d + 1 - d))).choose_spec.choose_spec.choose_spec.1
  letI := (complexChartTauOrientation (d + (0 + 2 * (d + 1 - d)))
    (borelApproximation D (0 + 2 * (d + 1 - d)))).choose
  letI := (complexChartTauOrientation (d + 1 + (0 + 2 * (d + 1 - d)))
    (borelApproximation Y (0 + 2 * (d + 1 - d)))).choose
  show DirectSum.lof ℂ ℕ (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) (0 + 2 * (d + 1 - d))
        ((bettiOrientedGysinPushforward ℂ (2 * (d + (0 + 2 * (d + 1 - d)))) (2 * (d + 1 + (0 + 2 * (d + 1 - d))))
          (borelApproximation D (0 + 2 * (d + 1 - d))) (borelApproximation Y (0 + 2 * (d + 1 - d)))
          (complexChartTauOrientation (d + (0 + 2 * (d + 1 - d)))
            (borelApproximation D (0 + 2 * (d + 1 - d)))).choose_spec.choose
          (complexChartTauOrientation (d + 1 + (0 + 2 * (d + 1 - d)))
            (borelApproximation Y (0 + 2 * (d + 1 - d)))).choose_spec.choose
          (borelApproximationMap f hf (0 + 2 * (d + 1 - d))) 0 (0 + 2 * (d + 1 - d)) (by omega))
          ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D 0 (0 + 2 * (d + 1 - d)) (by omega)).symm.toLinearMap
            (DirectSum.component ℂ ℕ
              (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) D k : Type)) 0
              (1 : BorelCohomologyRing D ℂ)))) =
    (letI := (hD (0 + 2 * (d + 1 - d))).choose
     letI := (hD (0 + 2 * (d + 1 - d))).choose_spec.choose
     letI := (hD (0 + 2 * (d + 1 - d))).choose_spec.choose_spec.choose
     letI := (hD (0 + 2 * (d + 1 - d))).choose_spec.choose_spec.choose_spec.1
     letI := (hY (0 + 2 * (d + 1 - d))).choose
     letI := (hY (0 + 2 * (d + 1 - d))).choose_spec.choose
     letI := (hY (0 + 2 * (d + 1 - d))).choose_spec.choose_spec.choose
     letI := (hY (0 + 2 * (d + 1 - d))).choose_spec.choose_spec.choose_spec.1
     letI := (complexChartTauOrientation (d + (0 + 2 * (d + 1 - d)))
       (borelApproximation D (0 + 2 * (d + 1 - d)))).choose
     letI := (complexChartTauOrientation (d + 1 + (0 + 2 * (d + 1 - d)))
       (borelApproximation Y (0 + 2 * (d + 1 - d)))).choose
     DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) (0 + 2 * (d + 1 - d))
       (bettiOrientedGysinPushforward ℂ (2 * (d + (0 + 2 * (d + 1 - d)))) (2 * (d + 1 + (0 + 2 * (d + 1 - d))))
         (borelApproximation D (0 + 2 * (d + 1 - d))) (borelApproximation Y (0 + 2 * (d + 1 - d)))
         (complexChartTauOrientation (d + (0 + 2 * (d + 1 - d)))
           (borelApproximation D (0 + 2 * (d + 1 - d)))).choose_spec.choose
         (complexChartTauOrientation (d + 1 + (0 + 2 * (d + 1 - d)))
           (borelApproximation Y (0 + 2 * (d + 1 - d)))).choose_spec.choose
         (borelApproximationMap f hf (0 + 2 * (d + 1 - d))) 0 (0 + 2 * (d + 1 - d)) (by omega)
         ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D 0 (0 + 2 * (d + 1 - d)) (by omega)).symm
           (DirectSum.component ℂ ℕ
             (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) D k : Type)) 0
             (1 : BorelCohomologyRing D ℂ)))))
  rfl

/-- The finite Borel complex Gysin pushforward of a homogeneous class along a codimension-one
equivariant map: for the stage `s = k + 2 * (d + 1 - d)` singled out by the definition in
degree `k`, it is the stage-`s` Betti oriented Gysin pushforward, for the complex-chart
orientations and stage charts chosen in the stage structures at stage `s`, of the stage-`s`
lift of the class along the Borel stability equivalence. -/
theorem finiteBorelComplexGysin_apply_of_stage
    {D Y : Type} [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (d : ℕ) [ChartedSpace (Fin d → ℂ) D] [ChartedSpace (Fin (d + 1) → ℂ) Y]
    (f : C(D, Y)) (hf : ∀ (t : ℂˣ) (x : D), f (t • x) = t • f x)
    (hD : BorelStageComplexManifolds D d) (hY : BorelStageComplexManifolds Y (d + 1))
    (k : ℕ) (a : borelCohomology (ModuleCat.of ℂ ℂ) D k)
    (s : ℕ) (hs : s = k + 2 * (d + 1 - d)) :
    finiteBorelComplexGysin (R := ℂ) d (d + 1) (Nat.le_succ d) f hf hD hY
        (DirectSum.lof ℂ ℕ (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) D k : Type)) k a) =
      letI := (hD s).choose
      letI := (hD s).choose_spec.choose
      letI := (hD s).choose_spec.choose_spec.choose
      letI := (hD s).choose_spec.choose_spec.choose_spec.1
      letI := (hY s).choose
      letI := (hY s).choose_spec.choose
      letI := (hY s).choose_spec.choose_spec.choose
      letI := (hY s).choose_spec.choose_spec.choose_spec.1
      letI := (complexChartTauOrientation (d + s) (borelApproximation D s)).choose
      letI := (complexChartTauOrientation (d + 1 + s) (borelApproximation Y s)).choose
      DirectSum.lof ℂ ℕ (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) s
        (bettiOrientedGysinPushforward ℂ (2 * (d + s)) (2 * (d + 1 + s))
          (borelApproximation D s) (borelApproximation Y s)
          (complexChartTauOrientation (d + s) (borelApproximation D s)).choose_spec.choose
          (complexChartTauOrientation (d + 1 + s) (borelApproximation Y s)).choose_spec.choose
          (borelApproximationMap f hf s) k s (by omega)
          ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D k s (by omega)).symm a)) := by
  subst hs
  unfold finiteBorelComplexGysin
  rw [DirectSum.toModule_lof]
  letI := (hD (k + 2 * (d + 1 - d))).choose
  letI := (hD (k + 2 * (d + 1 - d))).choose_spec.choose
  letI := (hD (k + 2 * (d + 1 - d))).choose_spec.choose_spec.choose
  letI := (hD (k + 2 * (d + 1 - d))).choose_spec.choose_spec.choose_spec.1
  letI := (hY (k + 2 * (d + 1 - d))).choose
  letI := (hY (k + 2 * (d + 1 - d))).choose_spec.choose
  letI := (hY (k + 2 * (d + 1 - d))).choose_spec.choose_spec.choose
  letI := (hY (k + 2 * (d + 1 - d))).choose_spec.choose_spec.choose_spec.1
  letI := (complexChartTauOrientation (d + (k + 2 * (d + 1 - d)))
    (borelApproximation D (k + 2 * (d + 1 - d)))).choose
  letI := (complexChartTauOrientation (d + 1 + (k + 2 * (d + 1 - d)))
    (borelApproximation Y (k + 2 * (d + 1 - d)))).choose
  show DirectSum.lof ℂ ℕ (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) (k + 2 * (d + 1 - d))
        ((bettiOrientedGysinPushforward ℂ (2 * (d + (k + 2 * (d + 1 - d)))) (2 * (d + 1 + (k + 2 * (d + 1 - d))))
          (borelApproximation D (k + 2 * (d + 1 - d))) (borelApproximation Y (k + 2 * (d + 1 - d)))
          (complexChartTauOrientation (d + (k + 2 * (d + 1 - d)))
            (borelApproximation D (k + 2 * (d + 1 - d)))).choose_spec.choose
          (complexChartTauOrientation (d + 1 + (k + 2 * (d + 1 - d)))
            (borelApproximation Y (k + 2 * (d + 1 - d)))).choose_spec.choose
          (borelApproximationMap f hf (k + 2 * (d + 1 - d))) k (k + 2 * (d + 1 - d)) (by omega))
          ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D k (k + 2 * (d + 1 - d)) (by omega)).symm.toLinearMap a)) =
    (letI := (hD (k + 2 * (d + 1 - d))).choose
     letI := (hD (k + 2 * (d + 1 - d))).choose_spec.choose
     letI := (hD (k + 2 * (d + 1 - d))).choose_spec.choose_spec.choose
     letI := (hD (k + 2 * (d + 1 - d))).choose_spec.choose_spec.choose_spec.1
     letI := (hY (k + 2 * (d + 1 - d))).choose
     letI := (hY (k + 2 * (d + 1 - d))).choose_spec.choose
     letI := (hY (k + 2 * (d + 1 - d))).choose_spec.choose_spec.choose
     letI := (hY (k + 2 * (d + 1 - d))).choose_spec.choose_spec.choose_spec.1
     letI := (complexChartTauOrientation (d + (k + 2 * (d + 1 - d)))
       (borelApproximation D (k + 2 * (d + 1 - d)))).choose
     letI := (complexChartTauOrientation (d + 1 + (k + 2 * (d + 1 - d)))
       (borelApproximation Y (k + 2 * (d + 1 - d)))).choose
     DirectSum.lof ℂ ℕ (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) (k + 2 * (d + 1 - d))
       (bettiOrientedGysinPushforward ℂ (2 * (d + (k + 2 * (d + 1 - d)))) (2 * (d + 1 + (k + 2 * (d + 1 - d))))
         (borelApproximation D (k + 2 * (d + 1 - d))) (borelApproximation Y (k + 2 * (d + 1 - d)))
         (complexChartTauOrientation (d + (k + 2 * (d + 1 - d)))
           (borelApproximation D (k + 2 * (d + 1 - d)))).choose_spec.choose
         (complexChartTauOrientation (d + 1 + (k + 2 * (d + 1 - d)))
           (borelApproximation Y (k + 2 * (d + 1 - d)))).choose_spec.choose
         (borelApproximationMap f hf (k + 2 * (d + 1 - d))) k (k + 2 * (d + 1 - d)) (by omega)
         ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D k (k + 2 * (d + 1 - d)) (by omega)).symm a)))
  rfl

/-- The finite Borel complex Gysin pushforward of `1` along a equivariant map of arbitrary complex codimension `e - d`:
for the stage `s = 2 * (e - d)` singled out by the definition in degree zero, it is the
stage-`s` Betti oriented Gysin pushforward, for the complex-chart orientations and stage charts
chosen in the stage structures at stage `s`, of the stage-`s` lift of the degree-zero Borel
unit class. -/
theorem finiteBorelComplexGysin_one_apply_of_stage_general
    {D Y : Type} [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (d e : ℕ) (hle : d ≤ e) [ChartedSpace (Fin d → ℂ) D] [ChartedSpace (Fin e → ℂ) Y]
    (f : C(D, Y)) (hf : ∀ (t : ℂˣ) (x : D), f (t • x) = t • f x)
    (hD : BorelStageComplexManifolds D d) (hY : BorelStageComplexManifolds Y e)
    (s : ℕ) (hs : s = 0 + 2 * (e - d)) :
    finiteBorelComplexGysin (R := ℂ) d e hle f hf hD hY 1 =
      letI := (hD s).choose
      letI := (hD s).choose_spec.choose
      letI := (hD s).choose_spec.choose_spec.choose
      letI := (hD s).choose_spec.choose_spec.choose_spec.1
      letI := (hY s).choose
      letI := (hY s).choose_spec.choose
      letI := (hY s).choose_spec.choose_spec.choose
      letI := (hY s).choose_spec.choose_spec.choose_spec.1
      letI := (complexChartTauOrientation (d + s) (borelApproximation D s)).choose
      letI := (complexChartTauOrientation (e + s) (borelApproximation Y s)).choose
      DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) s
        (bettiOrientedGysinPushforward ℂ (2 * (d + s)) (2 * (e + s))
          (borelApproximation D s) (borelApproximation Y s)
          (complexChartTauOrientation (d + s) (borelApproximation D s)).choose_spec.choose
          (complexChartTauOrientation (e + s) (borelApproximation Y s)).choose_spec.choose
          (borelApproximationMap f hf s) 0 s (by omega)
          ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D 0 s (by omega)).symm
            (DirectSum.component ℂ ℕ
              (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) D k : Type)) 0
              (1 : BorelCohomologyRing D ℂ)))) := by
  subst hs
  have h1 : (1 : BorelCohomologyRing D ℂ) =
      DirectSum.lof ℂ ℕ (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) D k : Type)) 0
        (DirectSum.component ℂ ℕ
          (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) D k : Type)) 0
          (1 : BorelCohomologyRing D ℂ)) := by
    rw [DirectSum.lof_eq_of, ← DirectSum.of_zero_one]
    congr 1
  unfold finiteBorelComplexGysin
  conv_lhs => rw [h1]
  rw [DirectSum.toModule_lof]
  letI := (hD (0 + 2 * (e - d))).choose
  letI := (hD (0 + 2 * (e - d))).choose_spec.choose
  letI := (hD (0 + 2 * (e - d))).choose_spec.choose_spec.choose
  letI := (hD (0 + 2 * (e - d))).choose_spec.choose_spec.choose_spec.1
  letI := (hY (0 + 2 * (e - d))).choose
  letI := (hY (0 + 2 * (e - d))).choose_spec.choose
  letI := (hY (0 + 2 * (e - d))).choose_spec.choose_spec.choose
  letI := (hY (0 + 2 * (e - d))).choose_spec.choose_spec.choose_spec.1
  letI := (complexChartTauOrientation (d + (0 + 2 * (e - d)))
    (borelApproximation D (0 + 2 * (e - d)))).choose
  letI := (complexChartTauOrientation (e + (0 + 2 * (e - d)))
    (borelApproximation Y (0 + 2 * (e - d)))).choose
  show DirectSum.lof ℂ ℕ (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) (0 + 2 * (e - d))
        ((bettiOrientedGysinPushforward ℂ (2 * (d + (0 + 2 * (e - d)))) (2 * (e + (0 + 2 * (e - d))))
          (borelApproximation D (0 + 2 * (e - d))) (borelApproximation Y (0 + 2 * (e - d)))
          (complexChartTauOrientation (d + (0 + 2 * (e - d)))
            (borelApproximation D (0 + 2 * (e - d)))).choose_spec.choose
          (complexChartTauOrientation (e + (0 + 2 * (e - d)))
            (borelApproximation Y (0 + 2 * (e - d)))).choose_spec.choose
          (borelApproximationMap f hf (0 + 2 * (e - d))) 0 (0 + 2 * (e - d)) (by omega))
          ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D 0 (0 + 2 * (e - d)) (by omega)).symm.toLinearMap
            (DirectSum.component ℂ ℕ
              (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) D k : Type)) 0
              (1 : BorelCohomologyRing D ℂ)))) =
    (letI := (hD (0 + 2 * (e - d))).choose
     letI := (hD (0 + 2 * (e - d))).choose_spec.choose
     letI := (hD (0 + 2 * (e - d))).choose_spec.choose_spec.choose
     letI := (hD (0 + 2 * (e - d))).choose_spec.choose_spec.choose_spec.1
     letI := (hY (0 + 2 * (e - d))).choose
     letI := (hY (0 + 2 * (e - d))).choose_spec.choose
     letI := (hY (0 + 2 * (e - d))).choose_spec.choose_spec.choose
     letI := (hY (0 + 2 * (e - d))).choose_spec.choose_spec.choose_spec.1
     letI := (complexChartTauOrientation (d + (0 + 2 * (e - d)))
       (borelApproximation D (0 + 2 * (e - d)))).choose
     letI := (complexChartTauOrientation (e + (0 + 2 * (e - d)))
       (borelApproximation Y (0 + 2 * (e - d)))).choose
     DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) (0 + 2 * (e - d))
       (bettiOrientedGysinPushforward ℂ (2 * (d + (0 + 2 * (e - d)))) (2 * (e + (0 + 2 * (e - d))))
         (borelApproximation D (0 + 2 * (e - d))) (borelApproximation Y (0 + 2 * (e - d)))
         (complexChartTauOrientation (d + (0 + 2 * (e - d)))
           (borelApproximation D (0 + 2 * (e - d)))).choose_spec.choose
         (complexChartTauOrientation (e + (0 + 2 * (e - d)))
           (borelApproximation Y (0 + 2 * (e - d)))).choose_spec.choose
         (borelApproximationMap f hf (0 + 2 * (e - d))) 0 (0 + 2 * (e - d)) (by omega)
         ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D 0 (0 + 2 * (e - d)) (by omega)).symm
           (DirectSum.component ℂ ℕ
             (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) D k : Type)) 0
             (1 : BorelCohomologyRing D ℂ)))))
  rfl

/-- The finite Borel complex Gysin pushforward of a homogeneous class along an arbitrary-codimension
equivariant map: for the stage `s = k + 2 * (e - d)` singled out by the definition in
degree `k`, it is the stage-`s` Betti oriented Gysin pushforward, for the complex-chart
orientations and stage charts chosen in the stage structures at stage `s`, of the stage-`s`
lift of the class along the Borel stability equivalence. -/
theorem finiteBorelComplexGysin_apply_of_stage_general
    {D Y : Type} [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (d e : ℕ) (hle : d ≤ e) [ChartedSpace (Fin d → ℂ) D] [ChartedSpace (Fin e → ℂ) Y]
    (f : C(D, Y)) (hf : ∀ (t : ℂˣ) (x : D), f (t • x) = t • f x)
    (hD : BorelStageComplexManifolds D d) (hY : BorelStageComplexManifolds Y e)
    (k : ℕ) (a : borelCohomology (ModuleCat.of ℂ ℂ) D k)
    (s : ℕ) (hs : s = k + 2 * (e - d)) :
    finiteBorelComplexGysin (R := ℂ) d e hle f hf hD hY
        (DirectSum.lof ℂ ℕ (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) D k : Type)) k a) =
      letI := (hD s).choose
      letI := (hD s).choose_spec.choose
      letI := (hD s).choose_spec.choose_spec.choose
      letI := (hD s).choose_spec.choose_spec.choose_spec.1
      letI := (hY s).choose
      letI := (hY s).choose_spec.choose
      letI := (hY s).choose_spec.choose_spec.choose
      letI := (hY s).choose_spec.choose_spec.choose_spec.1
      letI := (complexChartTauOrientation (d + s) (borelApproximation D s)).choose
      letI := (complexChartTauOrientation (e + s) (borelApproximation Y s)).choose
      DirectSum.lof ℂ ℕ (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) s
        (bettiOrientedGysinPushforward ℂ (2 * (d + s)) (2 * (e + s))
          (borelApproximation D s) (borelApproximation Y s)
          (complexChartTauOrientation (d + s) (borelApproximation D s)).choose_spec.choose
          (complexChartTauOrientation (e + s) (borelApproximation Y s)).choose_spec.choose
          (borelApproximationMap f hf s) k s (by omega)
          ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D k s (by omega)).symm a)) := by
  subst hs
  unfold finiteBorelComplexGysin
  rw [DirectSum.toModule_lof]
  letI := (hD (k + 2 * (e - d))).choose
  letI := (hD (k + 2 * (e - d))).choose_spec.choose
  letI := (hD (k + 2 * (e - d))).choose_spec.choose_spec.choose
  letI := (hD (k + 2 * (e - d))).choose_spec.choose_spec.choose_spec.1
  letI := (hY (k + 2 * (e - d))).choose
  letI := (hY (k + 2 * (e - d))).choose_spec.choose
  letI := (hY (k + 2 * (e - d))).choose_spec.choose_spec.choose
  letI := (hY (k + 2 * (e - d))).choose_spec.choose_spec.choose_spec.1
  letI := (complexChartTauOrientation (d + (k + 2 * (e - d)))
    (borelApproximation D (k + 2 * (e - d)))).choose
  letI := (complexChartTauOrientation (e + (k + 2 * (e - d)))
    (borelApproximation Y (k + 2 * (e - d)))).choose
  show DirectSum.lof ℂ ℕ (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) (k + 2 * (e - d))
        ((bettiOrientedGysinPushforward ℂ (2 * (d + (k + 2 * (e - d)))) (2 * (e + (k + 2 * (e - d))))
          (borelApproximation D (k + 2 * (e - d))) (borelApproximation Y (k + 2 * (e - d)))
          (complexChartTauOrientation (d + (k + 2 * (e - d)))
            (borelApproximation D (k + 2 * (e - d)))).choose_spec.choose
          (complexChartTauOrientation (e + (k + 2 * (e - d)))
            (borelApproximation Y (k + 2 * (e - d)))).choose_spec.choose
          (borelApproximationMap f hf (k + 2 * (e - d))) k (k + 2 * (e - d)) (by omega))
          ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D k (k + 2 * (e - d)) (by omega)).symm.toLinearMap a)) =
    (letI := (hD (k + 2 * (e - d))).choose
     letI := (hD (k + 2 * (e - d))).choose_spec.choose
     letI := (hD (k + 2 * (e - d))).choose_spec.choose_spec.choose
     letI := (hD (k + 2 * (e - d))).choose_spec.choose_spec.choose_spec.1
     letI := (hY (k + 2 * (e - d))).choose
     letI := (hY (k + 2 * (e - d))).choose_spec.choose
     letI := (hY (k + 2 * (e - d))).choose_spec.choose_spec.choose
     letI := (hY (k + 2 * (e - d))).choose_spec.choose_spec.choose_spec.1
     letI := (complexChartTauOrientation (d + (k + 2 * (e - d)))
       (borelApproximation D (k + 2 * (e - d)))).choose
     letI := (complexChartTauOrientation (e + (k + 2 * (e - d)))
       (borelApproximation Y (k + 2 * (e - d)))).choose
     DirectSum.lof ℂ ℕ (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) (k + 2 * (e - d))
       (bettiOrientedGysinPushforward ℂ (2 * (d + (k + 2 * (e - d)))) (2 * (e + (k + 2 * (e - d))))
         (borelApproximation D (k + 2 * (e - d))) (borelApproximation Y (k + 2 * (e - d)))
         (complexChartTauOrientation (d + (k + 2 * (e - d)))
           (borelApproximation D (k + 2 * (e - d)))).choose_spec.choose
         (complexChartTauOrientation (e + (k + 2 * (e - d)))
           (borelApproximation Y (k + 2 * (e - d)))).choose_spec.choose
         (borelApproximationMap f hf (k + 2 * (e - d))) k (k + 2 * (e - d)) (by omega)
         ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D k (k + 2 * (e - d)) (by omega)).symm a)))
  rfl

/-- Pullback of the pushforward of `1`: its pure degree `2 * (e - d)` component
is the restriction of the stage `2 * (e - d)` pushforward of the unit class. -/
theorem finiteBorelComplexGysin_pullback_one {D Y : Type}
    [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (d e : ℕ) (hle : d ≤ e)
    [ChartedSpace (Fin d → ℂ) D] [ChartedSpace (Fin e → ℂ) Y]
    (f : C(D, Y)) (hf : ∀ (t : ℂˣ) (x : D), f (t • x) = t • f x)
    (hD : BorelStageComplexManifolds D d) (hY : BorelStageComplexManifolds Y e) :
    letI := (hD (2 * (e - d))).choose
    letI := (hD (2 * (e - d))).choose_spec.choose
    letI := (hD (2 * (e - d))).choose_spec.choose_spec.choose
    letI := (hD (2 * (e - d))).choose_spec.choose_spec.choose_spec.1
    letI := (hY (2 * (e - d))).choose
    letI := (hY (2 * (e - d))).choose_spec.choose
    letI := (hY (2 * (e - d))).choose_spec.choose_spec.choose
    letI := (hY (2 * (e - d))).choose_spec.choose_spec.choose_spec.1
    letI := (complexChartTauOrientation (d + 2 * (e - d))
      (borelApproximation D (2 * (e - d)))).choose
    letI := (complexChartTauOrientation (e + 2 * (e - d))
      (borelApproximation Y (2 * (e - d)))).choose
    borelCohomologyRingPullback (R := ℂ) f hf
        (finiteBorelComplexGysin (R := ℂ) d e hle f hf hD hY 1) =
      DirectSum.lof ℂ ℕ (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) D k : Type))
        (2 * (e - d))
        ((borelRestriction (ModuleCat.of ℂ ℂ) f hf (2 * (e - d))).hom
          (bettiOrientedGysinPushforward ℂ (2 * (d + 2 * (e - d))) (2 * (e + 2 * (e - d)))
            (borelApproximation D (2 * (e - d))) (borelApproximation Y (2 * (e - d)))
            (complexChartTauOrientation (d + 2 * (e - d))
              (borelApproximation D (2 * (e - d)))).choose_spec.choose
            (complexChartTauOrientation (e + 2 * (e - d))
              (borelApproximation Y (2 * (e - d)))).choose_spec.choose
            (borelApproximationMap f hf (2 * (e - d))) 0 (2 * (e - d)) (by omega)
            (TopCat.singularCohomologyZeroOne (k := ℂ)
              (TopCat.of (borelApproximation D (2 * (e - d))))))) := by
  letI := (hD (2 * (e - d))).choose
  letI := (hD (2 * (e - d))).choose_spec.choose
  letI := (hD (2 * (e - d))).choose_spec.choose_spec.choose
  letI := (hD (2 * (e - d))).choose_spec.choose_spec.choose_spec.1
  letI := (hY (2 * (e - d))).choose
  letI := (hY (2 * (e - d))).choose_spec.choose
  letI := (hY (2 * (e - d))).choose_spec.choose_spec.choose
  letI := (hY (2 * (e - d))).choose_spec.choose_spec.choose_spec.1
  letI := (complexChartTauOrientation (d + 2 * (e - d))
    (borelApproximation D (2 * (e - d)))).choose
  letI := (complexChartTauOrientation (e + 2 * (e - d))
    (borelApproximation Y (2 * (e - d)))).choose
  have hcomp0 : DirectSum.component ℂ ℕ
        (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) D k : Type)) 0
        (1 : BorelCohomologyRing D ℂ) =
      TopCat.singularCohomologyZeroOne (k := ℂ)
        (TopCat.of (borelApproximation D 0)) := rfl
  have hunit : ∀ (n : ℕ), (borelStabilityEquiv (ModuleCat.of ℂ ℂ) D 0 n (by omega)).symm
        (DirectSum.component ℂ ℕ
          (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) D k : Type)) 0
          (1 : BorelCohomologyRing D ℂ)) =
      TopCat.singularCohomologyZeroOne (k := ℂ)
        (TopCat.of (borelApproximation D n)) := by
    intro n
    apply (borelStabilityEquiv (ModuleCat.of ℂ ℂ) D 0 n (by omega)).injective
    exact (LinearEquiv.apply_symm_apply _ _).trans
      (hcomp0.trans
        ((TauCeti.singularCohomologyMap_singularCohomologyZeroOne _).symm.trans
          (borelStabilityEquiv_apply ℂ (ModuleCat.of ℂ ℂ) D 0 n
            (by omega) _).symm))
  letI := (hD (2 * (e - d))).choose
  letI := (hD (2 * (e - d))).choose_spec.choose
  letI := (hD (2 * (e - d))).choose_spec.choose_spec.choose
  letI := (hD (2 * (e - d))).choose_spec.choose_spec.choose_spec.1
  letI := (hY (2 * (e - d))).choose
  letI := (hY (2 * (e - d))).choose_spec.choose
  letI := (hY (2 * (e - d))).choose_spec.choose_spec.choose
  letI := (hY (2 * (e - d))).choose_spec.choose_spec.choose_spec.1
  letI := (complexChartTauOrientation (d + 2 * (e - d))
    (borelApproximation D (2 * (e - d)))).choose
  letI := (complexChartTauOrientation (e + 2 * (e - d))
    (borelApproximation Y (2 * (e - d)))).choose
  rw [finiteBorelComplexGysin_one_apply_of_stage_general d e hle f hf hD hY
    (2 * (e - d)) (by omega)]
  have h1 := borelCohomologyRingPullback_apply_of f hf (2 * (e - d))
    (bettiOrientedGysinPushforward ℂ (2 * (d + 2 * (e - d))) (2 * (e + 2 * (e - d)))
      (borelApproximation D (2 * (e - d))) (borelApproximation Y (2 * (e - d)))
      (complexChartTauOrientation (d + 2 * (e - d))
        (borelApproximation D (2 * (e - d)))).choose_spec.choose
      (complexChartTauOrientation (e + 2 * (e - d))
        (borelApproximation Y (2 * (e - d)))).choose_spec.choose
      (borelApproximationMap f hf (2 * (e - d))) 0 (2 * (e - d)) (by omega)
      ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D 0 (2 * (e - d))
        (by omega)).symm
        (DirectSum.component ℂ ℕ
          (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) D k : Type)) 0
          (1 : BorelCohomologyRing D ℂ))))
  rw [hunit (2 * (e - d))] at h1
  rw [hunit (2 * (e - d))]
  exact h1

/-- Transport of the Euler representative along finite model inclusions: pulling
back along the inclusion in the target of the stage `k + 2 * (e - d)` Gysin
pushforward of the unit class equals the stage `2 * (e - d)` pushforward of the
unit class pulled back along the inclusion in the source. -/
theorem finiteBorelComplexGysin_euler_transport {D Y : Type}
    [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (d e : ℕ) (hle : d ≤ e) (hde : d < e)
    [ChartedSpace (Fin d → ℂ) D] [ChartedSpace (Fin e → ℂ) Y]
    (f : C(D, Y)) (hf : ∀ (t : ℂˣ) (x : D), f (t • x) = t • f x)
    (hD : BorelStageComplexManifolds D d) (hY : BorelStageComplexManifolds Y e)
    (hfEmb : ∀ n, letI := (hD n).choose_spec.choose_spec.choose
      letI := (hY n).choose_spec.choose_spec.choose
      TauCeti.SmoothEmbedding 𝓘(ℝ, Fin (d + n) → ℂ) 𝓘(ℝ, Fin (e + n) → ℂ) ∞
        (borelApproximation D n) (borelApproximation Y n))
    (hfEmbMap : ∀ n x, hfEmb n x = borelApproximationMap f hf n x)
    (hfImm : ∀ n, letI := (hD n).choose_spec.choose_spec.choose
      letI := cast (congrArg (fun m => ChartedSpace (Fin m → ℂ) (borelApproximation Y n))
        (show e + n = (e - d) + (d + n) by omega)) (hY n).choose_spec.choose_spec.choose
      Manifold.IsImmersion 𝓘(ℂ, Fin (d + n) → ℂ)
        𝓘(ℂ, Fin ((e - d) + (d + n)) → ℂ) ω (borelApproximationMap f hf n))
    (hinclDiff : ∀ {s t : ℕ} (hst : s ≤ t),
      letI := (hY s).choose_spec.choose_spec.choose
      letI := (hY t).choose_spec.choose_spec.choose
      letI := (hY s).choose_spec.choose_spec.choose_spec.1
      letI := (hY t).choose_spec.choose_spec.choose_spec.1
      ContMDiff 𝓘(ℂ, Fin (e + s) → ℂ) 𝓘(ℂ, Fin (e + t) → ℂ) ω
        (finiteModelInclusion Y s t hst))
    (hcomm : ∀ {s t : ℕ} (hst : s ≤ t) (x : borelApproximation D s),
      finiteModelInclusion Y s t hst (borelApproximationMap f hf s x) =
        borelApproximationMap f hf t (finiteModelInclusion D s t hst x))
    (hexact : ∀ {s t : ℕ} (hst : s ≤ t), Set.range (borelApproximationMap f hf s) =
      (finiteModelInclusion Y s t hst) ⁻¹' Set.range (borelApproximationMap f hf t))
    (hNormal : ∀ {s t : ℕ} (hst : s ≤ t),
      letI := (hD s).choose_spec.choose_spec.choose
      letI := (hD t).choose_spec.choose_spec.choose
      letI := (hY s).choose_spec.choose_spec.choose
      letI := (hY t).choose_spec.choose_spec.choose
      letI := cast (congrArg (fun n => ChartedSpace (Fin n → ℂ) (borelApproximation Y s))
        (show e + s = (e - d) + (d + s) by omega)) inferInstance
      letI := cast (congrArg (fun n => ChartedSpace (Fin n → ℂ) (borelApproximation Y t))
        (show e + t = (e - d) + (d + t) by omega)) inferInstance
      ∀ p : borelApproximation D s, ∃ hcarry :
      ((hfImm s).tangentRange p (by simp)) ≤
        ((hfImm t).tangentRange (finiteModelInclusion D s t hst p) (by simp)).comap
          (mfderiv 𝓘(ℂ, Fin ((e - d) + (d + s)) → ℂ) 𝓘(ℂ, Fin ((e - d) + (d + t)) → ℂ)
            ⇑(finiteModelInclusion Y s t hst) (borelApproximationMap f hf s p)).toLinearMap,
      Function.Bijective (((hfImm s).tangentRange p (by simp)).mapQ
        ((hfImm t).tangentRange (finiteModelInclusion D s t hst p) (by simp))
        (mfderiv 𝓘(ℂ, Fin ((e - d) + (d + s)) → ℂ) 𝓘(ℂ, Fin ((e - d) + (d + t)) → ℂ)
          ⇑(finiteModelInclusion Y s t hst) (borelApproximationMap f hf s p)).toLinearMap hcarry))
    (k : ℕ) :
    letI := (hD (2 * (e - d))).choose
    letI := (hD (2 * (e - d))).choose_spec.choose
    letI := (hD (2 * (e - d))).choose_spec.choose_spec.choose
    letI := (hD (2 * (e - d))).choose_spec.choose_spec.choose_spec.1
    letI := (hY (2 * (e - d))).choose
    letI := (hY (2 * (e - d))).choose_spec.choose
    letI := (hY (2 * (e - d))).choose_spec.choose_spec.choose
    letI := (hY (2 * (e - d))).choose_spec.choose_spec.choose_spec.1
    letI := (complexChartTauOrientation (d + 2 * (e - d))
      (borelApproximation D (2 * (e - d)))).choose
    letI := (complexChartTauOrientation (e + 2 * (e - d))
      (borelApproximation Y (2 * (e - d)))).choose
    letI := (hD (k + 2 * (e - d))).choose
    letI := (hD (k + 2 * (e - d))).choose_spec.choose
    letI := (hD (k + 2 * (e - d))).choose_spec.choose_spec.choose
    letI := (hD (k + 2 * (e - d))).choose_spec.choose_spec.choose_spec.1
    letI := (hY (k + 2 * (e - d))).choose
    letI := (hY (k + 2 * (e - d))).choose_spec.choose
    letI := (hY (k + 2 * (e - d))).choose_spec.choose_spec.choose
    letI := (hY (k + 2 * (e - d))).choose_spec.choose_spec.choose_spec.1
    letI := (complexChartTauOrientation (d + (k + 2 * (e - d)))
      (borelApproximation D (k + 2 * (e - d)))).choose
    letI := (complexChartTauOrientation (e + (k + 2 * (e - d)))
      (borelApproximation Y (k + 2 * (e - d)))).choose
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (finiteModelInclusion Y (2 * (e - d)) (k + 2 * (e - d)) (by omega))
        (0 + 2 * (e - d))).hom
      (bettiOrientedGysinPushforward ℂ (2 * (d + (k + 2 * (e - d))))
        (2 * (e + (k + 2 * (e - d))))
        (borelApproximation D (k + 2 * (e - d))) (borelApproximation Y (k + 2 * (e - d)))
        (complexChartTauOrientation (d + (k + 2 * (e - d)))
          (borelApproximation D (k + 2 * (e - d)))).choose_spec.choose
        (complexChartTauOrientation (e + (k + 2 * (e - d)))
          (borelApproximation Y (k + 2 * (e - d)))).choose_spec.choose
        (borelApproximationMap f hf (k + 2 * (e - d))) 0 (0 + 2 * (e - d)) (by omega)
        (TopCat.singularCohomologyZeroOne (k := ℂ)
          (TopCat.of (borelApproximation D (k + 2 * (e - d)))))) =
    bettiOrientedGysinPushforward ℂ (2 * (d + 2 * (e - d))) (2 * (e + 2 * (e - d)))
      (borelApproximation D (2 * (e - d))) (borelApproximation Y (2 * (e - d)))
      (complexChartTauOrientation (d + 2 * (e - d))
        (borelApproximation D (2 * (e - d)))).choose_spec.choose
      (complexChartTauOrientation (e + 2 * (e - d))
        (borelApproximation Y (2 * (e - d)))).choose_spec.choose
      (borelApproximationMap f hf (2 * (e - d))) 0 (0 + 2 * (e - d)) (by omega)
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          (finiteModelInclusion D (2 * (e - d)) (k + 2 * (e - d)) (by omega)) 0).hom
        (TopCat.singularCohomologyZeroOne (k := ℂ)
          (TopCat.of (borelApproximation D (k + 2 * (e - d))))))  := by
  have htr := bettiOrientedGysinPullback_finiteModelInclusion (d := d) (e := e) (s := 2 * (e - d)) (t := k + 2 * (e - d)) hde (by omega)
    f hf hD hY hfEmb hfEmbMap hfImm hinclDiff (hcomm (by omega)) (hexact (by omega))
    (hNormal (by omega)) (by omega) (by omega)
    (TopCat.singularCohomologyZeroOne (k := ℂ)
      (TopCat.of (borelApproximation D (k + 2 * (e - d)))))
  exact htr

/-- A homogeneous class maps under `finiteBorelComplexGysin` to a homogeneous class in
the degree shifted by twice the relative dimension. -/
theorem finiteBorelComplexGysin_lof {R : Type} [CommRing R]
    {D Y : Type} [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (d e : ℕ) (hle : d ≤ e)
    [ChartedSpace (Fin d → ℂ) D] [ChartedSpace (Fin e → ℂ) Y]
    (f : C(D, Y)) (hf : ∀ (t : ℂˣ) (x : D), f (t • x) = t • f x)
    (hD : BorelStageComplexManifolds D d) (hY : BorelStageComplexManifolds Y e)
    (k : ℕ) (a : borelCohomology (ModuleCat.of R R) D k) :
    ∃ b : borelCohomology (ModuleCat.of R R) Y (k + 2 * (e - d)),
      finiteBorelComplexGysin (R := R) d e hle f hf hD hY
          (DirectSum.lof R ℕ _ k a) =
        DirectSum.lof R ℕ _ (k + 2 * (e - d)) b := by
  unfold finiteBorelComplexGysin
  rw [DirectSum.toModule_lof]
  exact ⟨_, rfl⟩

end HodgeAtoms
