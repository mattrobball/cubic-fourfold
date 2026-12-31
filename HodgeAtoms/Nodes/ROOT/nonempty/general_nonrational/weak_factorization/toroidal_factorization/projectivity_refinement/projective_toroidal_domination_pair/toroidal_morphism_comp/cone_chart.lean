module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Geometry.Toric.Algebraic.Fan.AffineSpace.Scheme
public import TauCeti.Geometry.Toric.Algebraic.Fan.Over
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.chart_preimage
import TauCeti.Geometry.Toric.Algebraic.Fan.Equiv
import TauCeti.Geometry.Toric.Algebraic.Fan.Product.Isomorphism
import TauCeti.Geometry.Toric.Algebraic.Fan.SubfanScheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.fan_piece_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.smooth_fan
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_toroidal_domination_pair.toroidal_morphism_comp.orthant_chart

/-!
# The coordinate chart of a regular cone of a fan
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.Toric

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- Let `σ` be a cone of a fan which is the positive orthant in the coordinates `(L, LR)`. Its
affine chart has a smooth map to affine space, whose coordinate loci are the charts of the faces,
and over which the refinements of `σ` given by subdivisions of the orthant are pulled back. -/
@[blueprint "exists_cone_chart"]
theorem exists_cone_chart {R n k : Type} [Finite R] [Fintype n] [DecidableEq n] [Finite k]
    {Φ₀ : TauCeti.Toric.Fan ((Int.castAddHom ℝ).compLeft R)}
    (L : (n → ℤ) × (k → ℤ) ≃+ (R → ℤ)) (LR : ((n → ℝ) × (k → ℝ)) ≃ₗ[ℝ] (R → ℝ))
    (hL : ∀ x y, LR ((Int.castAddHom ℝ).compLeft n x, (Int.castAddHom ℝ).compLeft k y) =
      (Int.castAddHom ℝ).compLeft R (L (x, y)))
    (σ : Φ₀.cones) (hσ : PointedCone.map LR.toLinearMap
      ((PointedCone.positive ℝ (n → ℝ)).prod (⊥ : PointedCone ℝ (k → ℝ))) = σ.1) :
    ∃ (X : Scheme.{0}) (j : X ⟶ Φ₀.algebraicRealization) (p : X ⟶ 𝔸(n; 𝐒)),
      Smooth p ∧ IsOpenImmersion j ∧
      Set.range j = Set.range (Φ₀.affineToricChartι σ) ∧
      p ≫ (𝔸(n; 𝐒) ↘ 𝐒) = j ≫ Φ₀.algebraicRealizationStructureMap ∧
      (∀ (J : Set n) (τ : Φ₀.cones), τ.1 = PointedCone.hull ℝ
          ((fun i => LR (Pi.single i 1, 0)) '' J) → ∀ x : X,
        j x ∈ Set.range (Φ₀.affineToricChartι τ) ↔
          ∀ i ∉ J, p x ∉ (𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 i}) ∧
      ∀ (Θ Φ : TauCeti.Toric.Fan ((Int.castAddHom ℝ).compLeft n))
        (hn : IsIntegralLattice ((Int.castAddHom ℝ).compLeft n))
        (hΘ : Θ.IsSubdivision (Fan.affineSpace (Pi.basisFun ℤ n) hn)), Θ = Φ →
        ∀ (Ψ : TauCeti.Toric.Fan ((Int.castAddHom ℝ).compLeft R)) (hΨ : Ψ.IsSubdivision Φ₀),
          {κ | κ ∈ Ψ.cones ∧ κ ≤ σ.1} =
            PointedCone.map (LR.toLinearMap ∘ₗ LinearMap.inl ℝ (n → ℝ) (k → ℝ)) '' Θ.cones →
          ∀ {V P : Scheme.{0}} (s : P ⟶ V) (q : P ⟶ Θ.algebraicRealization) (w : V ⟶ X),
            IsPullback s q (w ≫ p) (hΘ.toFanHom.algebraicMap ≫
              (Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ n) hn).hom) →
            ∃ q' : P ⟶ Ψ.algebraicRealization,
              IsPullback s q' (w ≫ j) hΨ.toFanHom.algebraicMap := by
  classical
  have := Fintype.ofFinite k
  have := Fintype.ofFinite R
  have hn : IsIntegralLattice ((Int.castAddHom ℝ).compLeft n) :=
    isIntegralLattice_intCast_compLeft n
  have hk : IsIntegralLattice ((Int.castAddHom ℝ).compLeft k) :=
    isIntegralLattice_intCast_compLeft k
  let A := Fan.affineSpace (Pi.basisFun ℤ n) hn
  let Z := Fan.ofCone hk (isToricCone_bot (i := (Int.castAddHom ℝ).compLeft k))
  have hZ (κ : PointedCone ℝ (k → ℝ)) : κ ∈ Z.cones ↔ κ = ⊥ :=
    (Fan.mem_ofCone_cones _ _).trans
      ⟨fun h => le_bot_iff.1 h.le, fun h => h ▸ PointedCone.IsFaceOf.refl _⟩
  have hbasis (i : n) : (Int.castAddHom ℝ).compLeft n (Pi.basisFun ℤ n i) =
      (Pi.single i 1 : n → ℝ) := by
    funext j
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h]
  have hAmax : PointedCone.hull ℝ (Set.range fun i =>
      (Int.castAddHom ℝ).compLeft n (Pi.basisFun ℤ n i)) = PointedCone.positive ℝ (n → ℝ) := by
    refine le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_
    · rintro _ ⟨i, rfl⟩
      refine (PointedCone.mem_positive ℝ _).2 fun j => ?_
      simp only [hbasis, Pi.zero_apply, Pi.single_apply]
      split_ifs <;> norm_num
    · rw [← Finset.univ_sum_single v]
      refine sum_mem fun i _ => ?_
      have : (Pi.single i (v i) : n → ℝ) =
          (⟨v i, (PointedCone.mem_positive ℝ _).1 hv i⟩ : {c : ℝ // 0 ≤ c}) •
            (Int.castAddHom ℝ).compLeft n (Pi.basisFun ℤ n i) := by
        rw [hbasis]
        change _ = v i • (Pi.single i 1 : n → ℝ)
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hA (κ : PointedCone ℝ (n → ℝ)) :
      κ ∈ A.cones ↔ κ.IsFaceOf (PointedCone.positive ℝ (n → ℝ)) :=
    (Fan.mem_affineSpace_cones _ _).trans (by rw [hAmax])
  have hAZ (κ : PointedCone ℝ ((n → ℝ) × (k → ℝ))) :
      κ ∈ (A.prod Z).cones ↔ ∃ τ ∈ A.cones, κ = Submodule.prod τ ⊥ := by
    rw [Fan.mem_prod_cones]
    constructor
    · rintro ⟨τ, hτ, υ, hυ, rfl⟩
      exact ⟨τ, hτ, by rw [(hZ υ).1 hυ]⟩
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨τ, hτ, ⊥, (hZ ⊥).2 rfl, rfl⟩
  -- The product of the orthant and a zero cone is identified with the faces of `σ`.
  have hM : Submodule.prod (PointedCone.positive ℝ (n → ℝ)) (⊥ : PointedCone ℝ (k → ℝ)) ∈
      (A.prod Z).cones := (hAZ _).2 ⟨_, (hA _).2 (PointedCone.IsFaceOf.refl _), rfl⟩
  have hle (κ : PointedCone ℝ ((n → ℝ) × (k → ℝ))) (hκ : κ ∈ (A.prod Z).cones) :
      κ ≤ Submodule.prod (PointedCone.positive ℝ (n → ℝ)) ⊥ := by
    obtain ⟨τ, hτ, rfl⟩ := (hAZ κ).1 hκ
    exact Submodule.prod_mono ((hA τ).1 hτ).le le_rfl
  have hcone (κ : PointedCone ℝ ((n → ℝ) × (k → ℝ))) :
      (PointedCone.map LR.toLinearMap κ).IsFaceOf σ.1 ↔ κ ∈ (A.prod Z).cones := by
    rw [← hσ, PointedCone.isFaceOf_map_iff (f := LR.toLinearMap) LR.injective]
    refine ⟨fun h => (A.prod Z).mem_of_isFaceOf hM h, fun hκ => ?_⟩
    have := (A.prod Z).inf_isFaceOf_right hκ hM
    rwa [inf_eq_left.2 (hle κ hκ)] at this
  have hface (κ : PointedCone ℝ ((n → ℝ) × (k → ℝ))) (hκ : κ ∈ (A.prod Z).cones) :
      (PointedCone.map LR.toLinearMap κ).IsFaceOf σ.1 := (hcone κ).2 hκ
  let S : Set (PointedCone ℝ (R → ℝ)) := {τ | τ.IsFaceOf σ.1}
  have hS : S ⊆ Φ₀.cones := fun τ hτ => Φ₀.mem_of_isFaceOf σ.2 hτ
  have hSf : ∀ ⦃τ υ⦄, τ ∈ S → υ.IsFaceOf τ → υ ∈ S := fun _ _ hτ hυ => hυ.trans hτ
  have hlat (x : (n → ℤ) × (k → ℤ)) :
      LR ((Int.castAddHom ℝ).compLeft n x.1, (Int.castAddHom ℝ).compLeft k x.2) =
        (Int.castAddHom ℝ).compLeft R (L x) := hL x.1 x.2
  let e : FanEquiv (A.prod Z) (Φ₀.subfan S hS hSf) :=
    { latticeEquiv := L
      realEquiv := LR
      map_lattice := hlat
      map_mem := fun κ => by
        rw [Fan.subfan_cones]
        exact hcone κ }
  have he : IsIso e.toFanHom.algebraicMap := by
    refine ⟨e.symm.toFanHom.algebraicMap, ?_, ?_⟩
    · rw [← FanHom.algebraicMap_comp, ← FanHom.algebraicMap_id]
      congr 1
      refine FanHom.ext ?_
      rw [FanHom.comp_latticeMap, FanHom.id_latticeMap, FanEquiv.toFanHom_latticeMap,
        FanEquiv.toFanHom_latticeMap, FanEquiv.symm_latticeEquiv]
      exact AddMonoidHom.ext fun x => L.symm_apply_apply x
    · rw [← FanHom.algebraicMap_comp, ← FanHom.algebraicMap_id]
      congr 1
      refine FanHom.ext ?_
      rw [FanHom.comp_latticeMap, FanHom.id_latticeMap, FanEquiv.toFanHom_latticeMap,
        FanEquiv.toFanHom_latticeMap, FanEquiv.symm_latticeEquiv]
      exact AddMonoidHom.ext fun x => L.apply_symm_apply x
  let E₀ : FanHom (A.prod Z) Φ₀ := (Φ₀.subfanInclusion S hS hSf).comp e.toFanHom
  have hE₀lat (x : (n → ℤ) × (k → ℤ)) : E₀.latticeMap x = L x := by
    rw [FanHom.comp_latticeMap, Fan.subfanInclusion_latticeMap, FanEquiv.toFanHom_latticeMap]
    rfl
  have hE₀real (v : (n → ℝ) × (k → ℝ)) : E₀.realMap v = LR v := by
    rw [FanHom.comp_realMap, Fan.subfanInclusion_realMap, FanEquiv.toFanHom_realMap]
    rfl
  have hE₀realMap : E₀.realMap = LR.toLinearMap := LinearMap.ext hE₀real
  have hj : IsOpenImmersion E₀.algebraicMap := by
    rw [FanHom.algebraicMap_comp]
    infer_instance
  let iA := Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ n) hn
  let p := (FanHom.fst A Z).algebraicMap ≫ iA.hom
  have hfstsmooth : Smooth (FanHom.fst A Z).algebraicMap := by
    have : Smooth Z.algebraicRealizationStructureMap :=
      smooth_algebraicRealizationStructureMap Z
        (Fan.isRegular_ofCone hk (isRegularCone_bot hk))
    exact MorphismProperty.of_isPullback (P := @Smooth)
      (A.isPullback_fst_snd_algebraicMap Z).flip this
  -- A point lies in the chart of a face of the product exactly when its projection does.
  have hfstchart (F : A.cones) (G : (A.prod Z).cones) (hG : G.1 = Submodule.prod F.1 ⊥)
      (x : (A.prod Z).algebraicRealization) :
      x ∈ Set.range ((A.prod Z).affineToricChartι G) ↔
        (FanHom.fst A Z).algebraicMap x ∈ Set.range (A.affineToricChartι F) := by
    let O : Z.cones := ⟨⊥, (hZ ⊥).2 rfl⟩
    have hGF : G = A.prodCone Z F O := Subtype.ext hG
    have h1 := A.range_affineToricChartι_comp_algebraicProdComparison Z F O
    rw [A.range_affineToricChartProdMap Z F O, ← hGF] at h1
    have h2 : Set.range (Z.affineToricChartι O) = Set.univ := by
      refine Set.eq_univ_of_forall fun z => ?_
      obtain ⟨τ, y, hy⟩ := Z.exists_affineToricChartι_apply_eq z
      obtain rfl : τ = O := Subtype.ext ((hZ τ.1).1 τ.2)
      exact ⟨y, hy⟩
    rw [h2, Set.preimage_univ, Set.inter_univ] at h1
    have h3 : (A.algebraicProdComparison Z) ≫ pullback.fst _ _ = (FanHom.fst A Z).algebraicMap :=
      A.algebraicProdComparison_fst Z
    have h4 : (FanHom.fst A Z).algebraicMap x ∈ Set.range (A.affineToricChartι F) ↔
        A.algebraicProdComparison Z x ∈
          Set.range ((A.prod Z).affineToricChartι G ≫ A.algebraicProdComparison Z) := by
      rw [h1, Set.mem_preimage, ← h3, Scheme.Hom.comp_apply]
    rw [h4]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, rfl⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, (A.algebraicProdComparison Z).homeomorph.injective hy⟩
  have hrange (x : (A.prod Z).algebraicRealization) :
      E₀.algebraicMap x ∈ Set.range (Φ₀.affineToricChartι σ) := by
    let M : (A.prod Z).cones := ⟨_, hM⟩
    have h1 : σ.1 = M.1.map E₀.realMap := by
      rw [hE₀realMap]
      exact hσ.symm
    refine (algebraicMap_mem_range_affineToricChartι_iff E₀
      (by rw [hE₀realMap]; exact LR.injective) M σ h1 x).2 ?_
    obtain ⟨τ, y, hy⟩ := (A.prod Z).exists_affineToricChartι_apply_eq x
    exact range_affineToricChartι_mono (A.prod Z) (ρ := τ) (σ := M) (hle _ τ.2) ⟨y, hy⟩
  refine ⟨_, E₀.algebraicMap, p, inferInstance, hj, ?_, ?_, ?_, ?_⟩
  · refine Set.Subset.antisymm (Set.range_subset_iff.2 hrange) ?_
    rintro _ ⟨z, rfl⟩
    have hσS : σ.1 ∈ (Φ₀.subfan S hS hSf).cones := by
      rw [Fan.subfan_cones]
      exact PointedCone.IsFaceOf.refl σ.1
    have h1 := Φ₀.affineToricChartι_comp_subfanInclusion_algebraicMap S hS hSf ⟨σ.1, hσS⟩
    have h2 : Function.Surjective e.toFanHom.algebraicMap :=
      e.toFanHom.algebraicMap.homeomorph.surjective
    obtain ⟨x, hx⟩ := h2 ((Φ₀.subfan S hS hSf).affineToricChartι ⟨σ.1, hσS⟩ z)
    refine ⟨x, ?_⟩
    rw [FanHom.algebraicMap_comp, Scheme.Hom.comp_apply, hx, ← Scheme.Hom.comp_apply, h1]
  · change ((FanHom.fst A Z).algebraicMap ≫ iA.hom) ≫ (𝔸(n; 𝐒) ↘ 𝐒) = _
    rw [Category.assoc, FanHom.algebraicMap_comp_algebraicRealizationStructureMap]
    have h1 : iA.hom ≫ (𝔸(n; 𝐒) ↘ 𝐒) = A.algebraicRealizationStructureMap :=
      (Fan.isOver_affineSpaceAlgebraicIso_hom (Pi.basisFun ℤ n) hn).comp_over
    rw [h1, FanHom.algebraicMap_comp_algebraicRealizationStructureMap]
  · intro J τ hτ x
    let F : PointedCone ℝ (n → ℝ) := PointedCone.hull ℝ
      ((fun i => (Int.castAddHom ℝ).compLeft n (Pi.basisFun ℤ n i)) '' J)
    have hmapF : PointedCone.map LR.toLinearMap (Submodule.prod F ⊥) = τ.1 := by
      rw [hτ]
      have h1 : Submodule.prod F (⊥ : PointedCone ℝ (k → ℝ)) =
          PointedCone.map (LinearMap.inl ℝ (n → ℝ) (k → ℝ)) F := by
        ext ⟨a, b⟩
        constructor
        · rintro ⟨ha, hb⟩
          obtain rfl : b = 0 := (Submodule.mem_bot _).1 hb
          exact ⟨a, ha, rfl⟩
        · rintro ⟨c, hc, h⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact ⟨hc, zero_mem _⟩
      rw [h1]
      change Submodule.map _ (Submodule.map _ (Submodule.span _ _)) = Submodule.span _ _
      rw [Submodule.map_span, Submodule.map_span, ← Set.image_comp, ← Set.image_comp]
      refine congrArg _ (Set.image_congr fun i _ => ?_)
      simp only [Function.comp_apply, hbasis]
      rfl
    have hτσ : τ.1.IsFaceOf σ.1 := by
      have h1 : τ.1 ≤ σ.1 := by
        rw [← hmapF, ← hσ]
        refine Submodule.map_mono (Submodule.prod_mono (Submodule.span_le.2 ?_) le_rfl)
        rintro _ ⟨i, -, rfl⟩
        rw [← hAmax]
        exact Submodule.subset_span ⟨i, rfl⟩
      have := Φ₀.inf_isFaceOf_right τ.2 σ.2
      rwa [inf_eq_left.2 h1] at this
    have hG : Submodule.prod F (⊥ : PointedCone ℝ (k → ℝ)) ∈ (A.prod Z).cones :=
      (hcone _).1 (hmapF ▸ hτσ)
    have hF : F ∈ A.cones := by
      obtain ⟨F', hF', h1⟩ := (hAZ _).1 hG
      have h2 : F = F' := by
        refine SetLike.ext fun v => ?_
        have h3 := SetLike.ext_iff.1 h1 (v, 0)
        simpa [Submodule.mem_prod] using h3
      exact h2 ▸ hF'
    have h1 : τ.1 = PointedCone.map E₀.realMap (Submodule.prod F ⊥) := by
      rw [hE₀realMap]
      exact hmapF.symm
    change E₀.algebraicMap x ∈ _ ↔ _
    rw [algebraicMap_mem_range_affineToricChartι_iff E₀
      (by rw [hE₀realMap]; exact LR.injective) ⟨_, hG⟩ τ h1 x, hfstchart ⟨F, hF⟩ _ rfl x,
      mem_range_affineSpace_chart_iff hn J ⟨F, hF⟩ rfl]
    rfl
  · intro Θ Φ hn' hΘ _ Ψ hΨ hcones V P s q w hsq
    have hsq' : IsPullback s q (w ≫ (FanHom.fst A Z).algebraicMap) hΘ.toFanHom.algebraicMap := by
      refine IsPullback.of_iso hsq (Iso.refl _) (Iso.refl _) (Iso.refl _) iA.symm
        (by simp) (by simp) ?_ (by simp [iA])
      change (w ≫ (FanHom.fst A Z).algebraicMap ≫ iA.hom) ≫ iA.inv = _
      simp
    let g := hΘ.toFanHom.prodMap (FanHom.id Z)
    have hfst : IsPullback (FanHom.fst Θ Z).algebraicMap g.algebraicMap hΘ.toFanHom.algebraicMap
        (FanHom.fst A Z).algebraicMap := by
      refine IsPullback.of_bot (h₃₁ := Z.algebraicRealizationStructureMap)
        (v₂₁ := (FanHom.snd A Z).algebraicMap) (v₂₂ := A.algebraicRealizationStructureMap) ?_ ?_
        (A.isPullback_fst_snd_algebraicMap Z)
      · have e1 : g.algebraicMap ≫ (FanHom.snd A Z).algebraicMap =
            (FanHom.snd Θ Z).algebraicMap := by
          rw [← FanHom.algebraicMap_comp]
          congr 1
          refine FanHom.ext ?_
          rw [FanHom.comp_latticeMap, FanHom.snd_latticeMap, FanHom.snd_latticeMap,
            FanHom.prodMap_latticeMap, FanHom.id_latticeMap]
          rfl
        have e2 : hΘ.toFanHom.algebraicMap ≫ A.algebraicRealizationStructureMap =
            Θ.algebraicRealizationStructureMap :=
          FanHom.algebraicMap_comp_algebraicRealizationStructureMap _
        rw [e1, e2]
        exact Θ.isPullback_fst_snd_algebraicMap Z
      · rw [← FanHom.algebraicMap_comp, ← FanHom.algebraicMap_comp]
        congr 1
        refine FanHom.ext ?_
        rw [FanHom.comp_latticeMap, FanHom.comp_latticeMap, FanHom.fst_latticeMap,
          FanHom.fst_latticeMap, FanHom.prodMap_latticeMap]
        rfl
    obtain ⟨q₁, hq₁, hq₂⟩ := hfst.exists_lift q (s ≫ w) (by
      rw [Category.assoc]
      exact hsq'.w.symm)
    have h1 : IsPullback s q₁ w g.algebraicMap := by
      refine IsPullback.of_bot (v₂₁ := (FanHom.fst Θ Z).algebraicMap)
        (v₂₂ := (FanHom.fst A Z).algebraicMap) (h₃₁ := hΘ.toFanHom.algebraicMap) ?_ hq₂.symm
        hfst.flip
      rw [hq₁]
      exact hsq'
    have hcones' (κ : PointedCone ℝ (R → ℝ)) (hκ : κ ∈ Ψ.cones) (hκσ : κ ≤ σ.1) :
        ∃ τ ∈ Θ.cones, PointedCone.map
          (LR.toLinearMap ∘ₗ LinearMap.inl ℝ (n → ℝ) (k → ℝ)) τ = κ :=
      hcones.le ⟨hκ, hκσ⟩
    have hmap (τ : PointedCone ℝ (n → ℝ)) :
        PointedCone.map LR.toLinearMap (Submodule.prod τ ⊥) = PointedCone.map
          (LR.toLinearMap ∘ₗ LinearMap.inl ℝ (n → ℝ) (k → ℝ)) τ := by
      ext v
      constructor
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        obtain rfl : b = 0 := (Submodule.mem_bot _).1 hb
        exact ⟨a, ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨(a, 0), ⟨ha, zero_mem _⟩, rfl⟩
    have hΘZ (κ : PointedCone ℝ ((n → ℝ) × (k → ℝ))) :
        κ ∈ (Θ.prod Z).cones → ∃ τ ∈ Θ.cones, κ = Submodule.prod τ ⊥ := by
      rw [Fan.mem_prod_cones]
      rintro ⟨τ, hτ, υ, hυ, rfl⟩
      exact ⟨τ, hτ, by rw [(hZ υ).1 hυ]⟩
    have hmemΨ (τ : PointedCone ℝ (n → ℝ)) (hτ : τ ∈ Θ.cones) :
        PointedCone.map LR.toLinearMap (Submodule.prod τ ⊥) ∈ Ψ.cones := by
      rw [hmap]
      exact (hcones.ge ⟨τ, hτ, rfl⟩).1
    let E : FanHom (Θ.prod Z) Ψ :=
      { latticeMap := L.toAddMonoidHom
        realMap := LR.toLinearMap
        map_lattice := hlat
        map_cone := fun κ hκ => by
          obtain ⟨τ, hτ, rfl⟩ := hΘZ κ hκ
          exact ⟨_, hmemΨ τ hτ, le_rfl⟩ }
    have h2 : IsPullback E.algebraicMap g.algebraicMap hΨ.toFanHom.algebraicMap
        E₀.algebraicMap := by
      refine isPullback_fan_piece _ _ E E₀ (FanHom.ext ?_) L LR (fun _ => rfl) (fun _ => rfl)
        L LR hE₀lat hE₀real ?_ ?_ ?_
      · rw [FanHom.comp_latticeMap, FanHom.comp_latticeMap,
          TauCeti.Toric.Fan.IsSubdivision.toFanHom_latticeMap, FanHom.prodMap_latticeMap,
          TauCeti.Toric.Fan.IsSubdivision.toFanHom_latticeMap, FanHom.id_latticeMap]
        refine AddMonoidHom.ext fun x => ?_
        exact (hE₀lat x).symm
      · intro κ hκ
        obtain ⟨τ, hτ, rfl⟩ := hΘZ κ hκ
        exact hmemΨ τ hτ
      · intro κ hκ
        rw [hE₀realMap]
        exact hS (hface κ hκ)
      · intro κ hκ τ hτ hle'
        have h4 : κ ≤ σ.1 := by
          rw [hE₀realMap, TauCeti.Toric.Fan.IsSubdivision.toFanHom_realMap, PointedCone.map_id] at hle'
          exact hle'.trans (hface τ hτ).le
        obtain ⟨τ', hτ', h5⟩ := hcones' κ hκ h4
        exact ⟨Submodule.prod τ' ⊥, (Fan.mem_prod_cones _ _).2 ⟨τ', hτ', ⊥, (hZ ⊥).2 rfl, rfl⟩,
          (hmap τ').trans h5⟩
    exact ⟨q₁ ≫ E.algebraicMap, (h1.flip.paste_horiz h2).flip⟩

end HodgeAtoms
