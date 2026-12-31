module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.rational_fundamental_chart_local
public import HodgeAtoms.Nodes.def.relative_homology_tau_ceti_comparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Local.LocalHomology
public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePair
public import SymplecticGeometry.Topology.Category.TopCat.Monoidal
public import Mathlib.AlgebraicGeometry.Birational.Birational
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.cap_localization_analytic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.point_map_open_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.cap_localization_local_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.cap_localization_germ
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.NormalSlicePurity
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.FlattenedSupport

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicTopology
  AlgebraicTopology.Singular MonoidalCategory CartesianMonoidalCategory TauCeti Topology Metric
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The product chart at a smooth point of a divisor: a normal and a tangent coordinate in which
the divisor, its normal class and the two fundamental classes are standard. -/
@[blueprint "HodgeAtoms.capLocalization_model"]
theorem capLocalization_model
    (k : ℕ) (X V Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension (k + 1) X.hom]
    [IsProjective X.hom] (i : V ⟶ X)
    [AlgebraicGeometry.IsIntegral Y.left] [SmoothOfRelativeDimension k Y.hom] [IsProjective Y.hom]
    (r : Y ⟶ V) (U Z : Over (Spec (CommRingCat.of ℂ))) (j : U ⟶ X) [IsOpenImmersion j.left]
    (q : Z ⟶ U) [IsClosedImmersion q.left]
    [SmoothOfRelativeDimension (k + 1) U.hom] [SmoothOfRelativeDimension k Z.hom]
    (z : ComplexPoint Z)
    (hpreimage : ∀ x : ComplexPoint U,
      Point.map j x ∈ Set.range (Point.map i) ↔ x ∈ Set.range (Point.map q))
    (a : Z ⟶ V) [IsOpenImmersion a.left] (b : Z ⟶ Y) [IsOpenImmersion b.left]
    (hambient : q ≫ j = a ≫ i) (hresolution : b ≫ r = a)
    (ha : Function.Injective (Point.map a : ComplexPoint Z → ComplexPoint V))
    (h₂ : 2 * (k + 1 - k) = 2) :
    let Q := smoothClosedSupportNeighborhoodPair U Z q k (k + 1) z ⊤ (by trivial)
    let 𝔸 := ModuleCat.of ℚ ℚ
    let S := fun p : ℕ => (relativeHomologyTauCetiIso ℚ (puncturedPair ℂ p) (2 * p)).hom
      (standardComplexLocalClass ℚ p)
    ∃ (g : TopCat.of (Fin 1 → ℂ) ⊗ TopCat.of (Fin k → ℂ) ⟶ TopCat.of (ComplexPoint X))
      (σ : TopCat.of (Fin k → ℂ) ⟶ TopCat.of (ComplexPoint V))
      (τ : puncturedPair ℂ 1 ⟶ Q),
      IsOpenEmbedding g ∧
      σ (0 : Fin k → ℂ) = Point.map a z ∧
      (∀ w : ↑(TopCat.of (Fin 1 → ℂ) ⊗ TopCat.of (Fin k → ℂ)),
        g w ∈ Set.range (Point.map i) ↔ fst (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) w = (0 : Fin 1 → ℂ)) ∧
      (∀ t : Fin k → ℂ, Point.map i (σ t) =
        g (TopCat.prodHomeomorphTensorObj (Fin 1 → ℂ) (Fin k → ℂ) (0, t))) ∧
      (∀ v : Fin 1 → ℂ, Point.map j (TopPair.Hom.fst τ v).1 =
        g (lift (𝟙 (TopCat.of (Fin 1 → ℂ)))
          (TopCat.ofHom (ContinuousMap.const (Fin 1 → ℂ) (0 : Fin k → ℂ))) v)) ∧
      (relativeHomologyTauCetiIso ℚ Q 2).hom
          (h₂ ▸ smoothClosedSupportNormalClass U Z q k (k + 1) z ⊤ (by trivial)) =
        (TopPair.singularHomologyMap τ 𝔸 2).hom (S 1) ∧
      (∃ hg : Set.MapsTo g
          (fst (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) ⁻¹' ({0}ᶜ : Set (Fin 1 → ℂ)) ∪
            snd (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) ⁻¹' ({0}ᶜ : Set (Fin k → ℂ)))
          ({Point.map i (σ (0 : Fin k → ℂ))}ᶜ : Set (ComplexPoint X)),
        ∀ h : 2 + 2 * k = 2 * (k + 1),
          ((TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
              ({Point.map i (σ (0 : Fin k → ℂ))}ᶜ : Set (ComplexPoint X))).singularHomologyπ
                𝔸 (2 * (k + 1))).hom (rationalFundamentalClass (k + 1) X) =
            (TopPair.singularHomologyMap (TopPair.ofSubsetMap g hg) 𝔸 (2 * (k + 1))).hom
              ((TopPair.singularHomologyCoefficientMap (λ_ 𝔸).hom _ (2 * (k + 1))).hom
                ((TopCat.singularHomologyCrossRelPair (TopCat.of (Fin 1 → ℂ))
                    (TopCat.of (Fin k → ℂ)) ({0}ᶜ : Set _) ({0}ᶜ : Set _) 𝔸 𝔸 2 (2 * k)
                    (2 * (k + 1)) h).hom
                  ((S 1 : ((TopPair.ofSubset (X := TopCat.of (Fin 1 → ℂ))
                      ({0}ᶜ : Set _)).singularHomology 𝔸 2 : ModuleCat.{0} ℚ)) ⊗ₜ[ℚ]
                    (S k : ((TopPair.ofSubset (X := TopCat.of (Fin k → ℂ))
                      ({0}ᶜ : Set _)).singularHomology 𝔸 (2 * k) : ModuleCat.{0} ℚ)))))) ∧
      (∃ hσ : Set.MapsTo σ ({0}ᶜ : Set (Fin k → ℂ))
          ({σ (0 : Fin k → ℂ)}ᶜ : Set (ComplexPoint V)),
        ((TopPair.ofSubset (X := TopCat.of (ComplexPoint V))
            ({σ (0 : Fin k → ℂ)}ᶜ : Set (ComplexPoint V))).singularHomologyπ 𝔸 (2 * k)).hom
            (homologyMap ℚ (2 * k)
              (show TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint V) from
                TopCat.ofHom (Point.continuousMap r))
              (rationalFundamentalClass k Y)) =
          (TopPair.singularHomologyMap (TopPair.ofSubsetMap σ hσ) 𝔸 (2 * k)).hom
            (S k : ((TopPair.ofSubset (X := TopCat.of (Fin k → ℂ))
              ({0}ᶜ : Set _)).singularHomology 𝔸 (2 * k) : ModuleCat.{0} ℚ))) := by
  intro Q 𝔸 S
  -- the point and the two coordinate identifications
  let x₀ : ComplexPoint U := Point.map q z
  let p : ComplexPoint X := Point.map j x₀
  have hd : k + 1 - k = 1 := by omega
  let i0 : Fin (k + 1 - k) := ⟨0, by omega⟩
  have hi0 : ∀ t : Fin (k + 1 - k), t = i0 := fun t => Fin.ext (by
    have := t.isLt
    change t.val = 0
    omega)
  let ε : (Fin 1 → ℂ) ≃L[ℂ] (Fin (k + 1 - k) → ℂ) :=
    ({ toFun := fun v _ => v 0
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl
       invFun := fun w _ => w i0
       left_inv := fun v => by
         funext t
         rw [Subsingleton.elim t 0]
       right_inv := fun w => by
         funext t
         rw [hi0 t] } : (Fin 1 → ℂ) ≃ₗ[ℂ] (Fin (k + 1 - k) → ℂ)).toContinuousLinearEquiv
  have hε : ∀ v t, ε v t = v 0 := fun _ _ => rfl
  let Llin : ((Fin k → ℂ) × (Fin (k + 1 - k) → ℂ)) ≃ₗ[ℂ] (Fin (k + 1) → ℂ) :=
    { toFun := fun v => Fin.cons (v.2 i0) v.1
      map_add' := fun v w => by
        funext t
        refine Fin.cases ?_ (fun s => ?_) t
        · rfl
        · simp
      map_smul' := fun c v => by
        funext t
        refine Fin.cases ?_ (fun s => ?_) t
        · rfl
        · simp
      invFun := fun y => (Fin.tail y, fun _ => y 0)
      left_inv := fun v => by
        change (Fin.tail (Fin.cons (v.2 i0) v.1 : Fin (k + 1) → ℂ),
          fun _ : Fin (k + 1 - k) => (Fin.cons (v.2 i0) v.1 : Fin (k + 1) → ℂ) 0) = v
        refine Prod.ext (Fin.tail_cons (α := fun _ => ℂ) (v.2 i0) v.1) ?_
        funext t
        rw [hi0 t]
        rfl
      right_inv := fun y => Fin.cons_self_tail y }
  let L : ((Fin k → ℂ) × (Fin (k + 1 - k) → ℂ)) ≃L[ℂ] (Fin (k + 1) → ℂ) :=
    Llin.toContinuousLinearEquiv
  have hLsymm : ∀ y, L.symm y = (Fin.tail y, fun _ => y 0) := fun _ => rfl
  have hLr : ∀ (c : ℝ) y, L.symm (c • y) = c • L.symm y := fun c y =>
    (L.symm.toLinearEquiv.toLinearMap.restrictScalars ℝ).map_smul c y
  -- the flattening chart and the support neighbourhood
  let std := smoothClosedSupportRestrictionChart U Z q k (k + 1) z ⊤
  have hxstd : x₀ ∈ std.source :=
    smoothClosedSupportRestrictionChart_mem_source U Z q k (k + 1) z ⊤ (by trivial)
  obtain ⟨e, hxe, heq, hsymm, hc, hc'⟩ := capLocalization_flattening U Z q k (k + 1) z L
  let h := flattenedSupportHomeomorph (Fin k → ℂ) (k + 1 - k) std x₀ hxstd
  let r₀ := flattenedSupportRadius (Fin k → ℂ) (k + 1 - k) std x₀ hxstd
  obtain ⟨a₁, ha₁c, ha₁0, -, -, ha₁⟩ := capLocalization_univBall (std x₀) r₀
    (flattenedSupportRadius_pos (Fin k → ℂ) (k + 1 - k) std x₀ hxstd)
  have hh : ∀ v, (h v).1 = std.symm (std x₀ + a₁ v • v) := by
    intro v
    rw [← ha₁]
    rfl
  have hstdx : std x₀ = (localChart Z k z z, 0) :=
    smoothClosedSupportRestrictionChart_center U Z q k (k + 1) z ⊤
  have hmem : ∀ v, (h v).1 ∈ Set.range (Point.map q) ↔ v.2 = 0 := fun v =>
    flattenedSupportHomeomorph_mem_support_iff (Fin k → ℂ) (k + 1 - k) std x₀ hxstd
      (Set.range (Point.map q))
      (smoothClosedSupportRestrictionChart_mem_range_iff U Z q k (k + 1) z ⊤)
      (congrArg Prod.snd hstdx) v
  have hh0 : (h 0).1 = x₀ := by
    rw [hh, smul_zero, add_zero]
    exact std.left_inv hxstd
  -- the product chart
  have hjo := (pointMap_isOpenEmbedding_and_range j).1
  let swap : ↑(TopCat.of (Fin 1 → ℂ) ⊗ TopCat.of (Fin k → ℂ)) ≃ₜ
      (Fin k → ℂ) × (Fin (k + 1 - k) → ℂ) :=
    (TopCat.prodHomeomorphTensorObj (Fin 1 → ℂ) (Fin k → ℂ)).symm.trans
      ((Homeomorph.prodComm _ _).trans ((Homeomorph.refl _).prodCongr ε.toHomeomorph))
  have hswap : ∀ v t, swap (TopCat.prodHomeomorphTensorObj (Fin 1 → ℂ) (Fin k → ℂ) (v, t)) =
      (t, ε v) := by
    intro v t
    change (Homeomorph.refl _).prodCongr ε.toHomeomorph ((Homeomorph.prodComm _ _)
      ((TopCat.prodHomeomorphTensorObj (Fin 1 → ℂ) (Fin k → ℂ)).symm
        (TopCat.prodHomeomorphTensorObj (Fin 1 → ℂ) (Fin k → ℂ) (v, t)))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  have hsw : ∀ w, swap w = (snd (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) w,
      ε (fst (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) w)) := by
    intro w
    obtain ⟨⟨v, t⟩, rfl⟩ :=
      (TopCat.prodHomeomorphTensorObj (Fin 1 → ℂ) (Fin k → ℂ)).surjective w
    rw [hswap]
    exact Prod.ext
      (TopCat.snd_prodHomeomorphTensorObj (Fin 1 → ℂ) (Fin k → ℂ) (v, t)).symm
      (congrArg ε (TopCat.fst_prodHomeomorphTensorObj (Fin 1 → ℂ) (Fin k → ℂ) (v, t)).symm)
  have hgemb : IsOpenEmbedding (fun w => Point.map j (h (swap w)).1) := by
    have hW : IsOpen (smoothClosedSupportNeighborhood U Z q k (k + 1) z ⊤ (by trivial) :
        Set (ComplexPoint U)) := TopologicalSpace.Opens.isOpen _
    exact hjo.comp (hW.isOpenEmbedding_subtypeVal.comp
      (h.isOpenEmbedding.comp swap.isOpenEmbedding))
  let g : TopCat.of (Fin 1 → ℂ) ⊗ TopCat.of (Fin k → ℂ) ⟶ TopCat.of (ComplexPoint X) :=
    TopCat.ofHom ⟨fun w => Point.map j (h (swap w)).1, hgemb.continuous⟩
  have hg : ∀ w, g w = Point.map j (h (swap w)).1 := fun _ => rfl
  have hgt : ∀ v t, g (TopCat.prodHomeomorphTensorObj (Fin 1 → ℂ) (Fin k → ℂ) (v, t)) =
      Point.map j (h (t, ε v)).1 := fun v t => by rw [hg, hswap]
  -- the tangent parametrization of the divisor
  have hqemb := ComplexPoint.isClosedEmbedding_map_of_closedImmersion q
  let eq₀ := hqemb.isEmbedding.toHomeomorph
  have hrange : ∀ t : Fin k → ℂ, (h (t, 0)).1 ∈ Set.range (Point.map q) := fun t =>
    (hmem (t, 0)).2 rfl
  let zt : (Fin k → ℂ) → ComplexPoint Z := fun t => eq₀.symm ⟨(h (t, 0)).1, hrange t⟩
  have hzt : ∀ t, Point.map q (zt t) = (h (t, 0)).1 := fun t =>
    congrArg Subtype.val (eq₀.apply_symm_apply ⟨(h (t, 0)).1, hrange t⟩)
  have hztc : Continuous zt := by
    refine eq₀.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    exact continuous_subtypeVal.comp (h.continuous.comp (continuous_id.prodMk continuous_const))
  let σ : TopCat.of (Fin k → ℂ) ⟶ TopCat.of (ComplexPoint V) :=
    TopCat.ofHom ⟨fun t => Point.map a (zt t), (Point.continuous_map a).comp hztc⟩
  have hσ : ∀ t : Fin k → ℂ, σ t = Point.map a (zt t) := fun _ => rfl
  have hiσ : ∀ t : Fin k → ℂ, Point.map i (σ t) = Point.map j (h (t, 0)).1 := by
    intro t
    rw [hσ, ← hzt, ← Point.map_comp_apply, ← Point.map_comp_apply, hambient]
  have hzt0 : zt 0 = z := by
    refine hqemb.injective ?_
    rw [hzt]
    exact hh0
  have hσ0 : σ (0 : Fin k → ℂ) = Point.map a z := by rw [hσ, hzt0]
  have hp : Point.map i (σ (0 : Fin k → ℂ)) = p := by
    rw [hiσ]
    exact congrArg (Point.map j) hh0
  -- the normal class
  have hεm : Set.MapsTo (TopCat.ofHom (X := Fin 1 → ℂ) (Y := Fin (k + 1 - k) → ℂ)
      ⟨ε, ε.continuous⟩) ({0}ᶜ) ({0}ᶜ) := by
    intro v hv h0
    exact hv (ε.injective (h0.trans (map_zero ε).symm))
  let τ : puncturedPair ℂ 1 ⟶ Q := TopPair.ofSubsetMap _ hεm ≫
    normalSliceSection (Fin k → ℂ) (k + 1 - k) ≫
      (smoothClosedSupportNeighborhoodPairIso U Z q k (k + 1) z ⊤ (by trivial)).hom
  have hτ : ∀ v : Fin 1 → ℂ, TopPair.Hom.fst τ v =
      TopPair.Hom.fst (smoothClosedSupportNeighborhoodPairIso U Z q k (k + 1) z ⊤
        (by trivial)).hom (0, ε v) := by
    intro v
    dsimp only [τ]
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst]
    rfl
  have hν := capLocalization_normalClass U Z q k (k + 1) z (by trivial) hd h₂ ε hε τ hτ
  -- the holomorphic chart of the ambient variety at the point
  obtain ⟨φ, hφ, hpφ, hφp, -, hφsymm⟩ := capLocalization_chartPush U X (k + 1) j
    (e.transHomeomorph L.toHomeomorph) hc hc' x₀ hxe
  have hfundX := capLocalization_fundamentalLocal (k + 1) X φ hφ p hpφ
  -- the model of `ℂ^{k+1}` as normal line times tangent space
  let κh : ↑(TopCat.of (Fin 1 → ℂ) ⊗ TopCat.of (Fin k → ℂ)) ≃ₜ (Fin (k + 1) → ℂ) :=
    swap.trans L.toHomeomorph
  let κ : TopCat.of (Fin 1 → ℂ) ⊗ TopCat.of (Fin k → ℂ) ⟶ TopCat.of (Fin (k + 1) → ℂ) :=
    TopCat.ofHom ⟨κh, κh.continuous⟩
  have hκ : ∀ w, (κ w : Fin (k + 1) → ℂ) =
      Fin.cons ((fst (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) w : Fin 1 → ℂ) 0)
        (snd (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) w) := by
    intro w
    change L (swap w) = _
    rw [hsw]
    rfl
  have hswap0 : ∀ w, swap w = 0 ↔
      fst (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) w = (0 : Fin 1 → ℂ) ∧
        snd (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) w = (0 : Fin k → ℂ) := by
    intro w
    rw [hsw, Prod.mk_eq_zero, and_comm]
    exact and_congr_left' ε.map_eq_zero_iff
  have hκm : Set.MapsTo κ
      (fst (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) ⁻¹' ({0}ᶜ : Set (Fin 1 → ℂ)) ∪
        snd (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) ⁻¹' ({0}ᶜ : Set (Fin k → ℂ)))
      ({0}ᶜ : Set (Fin (k + 1) → ℂ)) := by
    intro w hw h0
    have h1 : swap w = 0 := L.map_eq_zero_iff.1 h0
    rw [hswap0] at h1
    exact hw.elim (fun h2 => h2 h1.1) (fun h2 => h2 h1.2)
  have hswapinj : ∀ w, h (swap w) = h 0 → swap w = 0 := fun w hw => h.injective hw
  have hgp : ∀ w, g w = p ↔ swap w = 0 := by
    intro w
    constructor
    · intro hw
      exact h.injective (Subtype.ext ((hjo.injective hw).trans hh0.symm))
    · intro hw
      rw [hg, hw, hh0]
  have hgm : Set.MapsTo g
      (fst (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) ⁻¹' ({0}ᶜ : Set (Fin 1 → ℂ)) ∪
        snd (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) ⁻¹' ({0}ᶜ : Set (Fin k → ℂ)))
      ({Point.map i (σ (0 : Fin k → ℂ))}ᶜ : Set (ComplexPoint X)) := by
    intro w hw h0
    have h1 := (hgp w).1 (h0.trans hp)
    rw [hswap0] at h1
    exact hw.elim (fun h2 => h2 h1.1) (fun h2 => h2 h1.2)
  -- the two maps of `ℂ^{k+1}` into the ambient variety
  let F₁ : TopCat.of (Fin (k + 1) → ℂ) ⟶ TopCat.of (ComplexPoint X) :=
    TopCat.ofHom ⟨fun y => Point.map j (h (L.symm y)).1,
      hjo.continuous.comp (continuous_subtypeVal.comp (h.continuous.comp L.symm.continuous))⟩
  have hF₁ : ∀ y, F₁ y = Point.map j (h (L.symm y)).1 := fun _ => rfl
  have hF₁p : ∀ y : Fin (k + 1) → ℂ, F₁ y = p ↔ y = 0 := by
    intro y
    constructor
    · intro hy
      have h1 : h (L.symm y) = h 0 := Subtype.ext ((hjo.injective hy).trans hh0.symm)
      exact L.symm.map_eq_zero_iff.1 (h.injective h1)
    · intro hy
      rw [hF₁, hy, map_zero, hh0]
  have hF₁m : Set.MapsTo F₁ ({0}ᶜ : Set (Fin (k + 1) → ℂ))
      ({Point.map i (σ (0 : Fin k → ℂ))}ᶜ : Set (ComplexPoint X)) :=
    fun y hy h0 => hy ((hF₁p y).1 (h0.trans hp))
  have hcomp : TopPair.ofSubsetMap κ hκm ≫ TopPair.ofSubsetMap F₁ hF₁m =
      TopPair.ofSubsetMap g hgm := by
    apply TopPair.hom_ext_of_fst
    rw [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst,
      TopPair.ofSubsetMap_fst]
    ext w : 1
    change Point.map j (h (L.symm (L (swap w)))).1 = Point.map j (h (swap w)).1
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hX : ((TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
        ({p}ᶜ : Set (ComplexPoint X))).singularHomologyπ 𝔸 (2 * (k + 1))).hom
          (rationalFundamentalClass (k + 1) X) =
      (TopPair.singularHomologyMap (TopPair.ofSubsetMap F₁ (B := ({0}ᶜ : Set (Fin (k + 1) → ℂ)))
        (B' := ({p}ᶜ : Set (ComplexPoint X))) (fun y hy h0 => hy ((hF₁p y).1 h0)))
          𝔸 (2 * (k + 1))).hom (S (k + 1)) := by
    let M := chartModelEmbedding (k + 1) φ p hpφ
    have hMs : M.source = Set.univ := chartModelEmbedding_source (k + 1) φ p hpφ
    let F₂ : TopCat.of (Fin (k + 1) → ℂ) ⟶ TopCat.of (ComplexPoint X) :=
      TopCat.ofHom ⟨M, (M.isOpenEmbedding hMs).continuous⟩
    have hF₂p : ∀ y : Fin (k + 1) → ℂ, F₂ y = p ↔ y = 0 := by
      intro y
      have h0 : F₂ (0 : Fin (k + 1) → ℂ) = p := chartModelEmbedding_zero (k + 1) φ p hpφ
      constructor
      · intro hy
        exact (M.isOpenEmbedding hMs).injective (hy.trans h0.symm)
      · intro hy
        rw [hy, h0]
    have hF₂m : Set.MapsTo F₂ ({0}ᶜ : Set (Fin (k + 1) → ℂ))
        ({p}ᶜ : Set (ComplexPoint X)) := fun y hy h0 => hy ((hF₂p y).1 h0)
    have hpair : chartModelEmbeddingPair (k + 1) φ p hpφ = TopPair.ofSubsetMap F₂ hF₂m := by
      apply TopPair.hom_ext_of_fst
      rw [TopPair.ofSubsetMap_fst]
      rfl
    obtain ⟨a₂, ha₂c, ha₂0, -, -, ha₂⟩ := capLocalization_univBall (φ p)
      (chartRadius (k + 1) φ p hpφ) (chartRadius_pos (k + 1) φ p hpφ)
    have hφp' : φ p = L (std x₀) := by
      rw [hφp]
      exact congrArg L (heq x₀)
    have hxv : std x₀ ∈ e.target := by
      rw [← heq]
      exact e.map_source hxe
    have hopen : IsOpen {y : Fin (k + 1) → ℂ | std x₀ + L.symm y ∈ e.target} :=
      e.open_target.preimage (continuous_const.add L.symm.continuous)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 (by
      change std x₀ + L.symm 0 ∈ e.target
      rw [map_zero, add_zero]
      exact hxv)
    let G : (Fin (k + 1) → ℂ) → ComplexPoint X := fun y =>
      Point.map j (e.symm (std x₀ + L.symm y))
    have hG : ContinuousOn G (ball 0 δ) := by
      refine hjo.continuous.comp_continuousOn ?_
      exact e.continuousOn_symm.comp (continuous_const.add L.symm.continuous).continuousOn hball
    have hGp : ∀ y ∈ ball (0 : Fin (k + 1) → ℂ) δ, G y = p ↔ y = 0 := by
      intro y hy
      have hx : e.symm (std x₀) = x₀ := by
        rw [← heq]
        exact e.left_inv hxe
      constructor
      · intro h0
        have h1 : e.symm (std x₀ + L.symm y) = e.symm (std x₀) :=
          (hjo.injective h0).trans hx.symm
        have h2 := e.symm.injOn (hball hy) hxv h1
        exact L.symm.map_eq_zero_iff.1 (add_eq_left.1 h2)
      · intro h0
        change Point.map j (e.symm (std x₀ + L.symm y)) = p
        rw [h0, map_zero, add_zero, hx]
    have hnear : ∀ c : (Fin (k + 1) → ℂ) → ℝ, Continuous c →
        ∀ᶠ y in 𝓝 (0 : Fin (k + 1) → ℂ), std x₀ + c y • L.symm y ∈ e.target := by
      intro c hc0
      have hcont : ContinuousAt (fun y : Fin (k + 1) → ℂ => std x₀ + c y • L.symm y) 0 :=
        (continuous_const.add (hc0.smul L.symm.continuous)).continuousAt
      refine hcont.preimage_mem_nhds (e.open_target.mem_nhds ?_)
      rw [map_zero, smul_zero, add_zero]
      exact hxv
    have h₁ : ∀ᶠ y in 𝓝 (0 : Fin (k + 1) → ℂ), F₁ y = G (a₁ (L.symm y) • y) := by
      filter_upwards [hnear (fun y => a₁ (L.symm y)) (ha₁c.comp L.symm.continuous)] with y hy
      change Point.map j (h (L.symm y)).1 = Point.map j (e.symm (std x₀ + L.symm (_ • y)))
      rw [hLr, hh, hsymm _ hy]
    have h₂' : ∀ᶠ y in 𝓝 (0 : Fin (k + 1) → ℂ), F₂ y = G (a₂ y • y) := by
      refine Filter.Eventually.of_forall fun y => ?_
      change φ.symm (OpenPartialHomeomorph.univBall (φ p) (chartRadius (k + 1) φ p hpφ) y) =
        Point.map j (e.symm (std x₀ + L.symm (a₂ y • y)))
      rw [ha₂, hφsymm]
      change Point.map j (e.symm (L.symm (φ p + a₂ y • y))) = _
      rw [hφp', map_add, ContinuousLinearEquiv.symm_apply_apply]
    have hgerm := capLocalization_germ (M := TopCat.of (ComplexPoint X)) p F₁ F₂ hF₁p hF₂p G δ
      hδ hG hGp (fun y => a₁ (L.symm y)) a₂ (ha₁c.comp L.symm.continuous) ha₂c
      (fun _ => ha₁0 _) ha₂0 h₁ h₂' (fun y hy h0 => hy ((hF₁p y).1 h0)) hF₂m (2 * (k + 1))
    rw [hgerm, ← hpair]
    exact hfundX
  -- the chart of the resolution
  let ζ := localChart Z k z
  have hz : z ∈ ζ.source := mem_localChart_source Z k z
  have hζ : ζ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin k → ℂ) ω (ComplexPoint Z) :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, Fin k → ℂ)) (n := ω) z
  obtain ⟨ψ, hψ, hbψ, hψb, hψt, hψsymm⟩ := capLocalization_chartPush Z Y k b ζ
    (contMDiffOn_of_mem_maximalAtlas hζ) (contMDiffOn_symm_of_mem_maximalAtlas hζ) z hz
  have hfundY := capLocalization_fundamentalLocal k Y ψ hψ (Point.map b z) hbψ
  have hfiber : ∀ y : ComplexPoint Y, Point.map r y = Point.map a z → y = Point.map b z :=
    fun y hy => capLocalization_resolution_fiber V Y Z r a b hresolution z y hy
  have hrb : ∀ w : ComplexPoint Z, Point.map r (Point.map b w) = Point.map a w := fun w => by
    rw [← Point.map_comp_apply, hresolution]
  -- the two maps of `ℂ^k` into the divisor
  have hσp : ∀ t : Fin k → ℂ, σ t = Point.map a z ↔ t = 0 := by
    intro t
    constructor
    · intro ht
      have h1 : zt t = z := ha ht
      have h2 : h (t, 0) = h 0 := by
        refine Subtype.ext ?_
        rw [← hzt, h1, hh0]
      exact congrArg Prod.fst (h.injective h2)
    · intro ht
      rw [ht, hσ0]
  have hσm : Set.MapsTo σ ({0}ᶜ : Set (Fin k → ℂ))
      ({σ (0 : Fin k → ℂ)}ᶜ : Set (ComplexPoint V)) :=
    fun t ht h0 => ht ((hσp t).1 (h0.trans hσ0))
  have hY : ((TopPair.ofSubset (X := TopCat.of (ComplexPoint V))
        ({Point.map a z}ᶜ : Set (ComplexPoint V))).singularHomologyπ 𝔸 (2 * k)).hom
          (homologyMap ℚ (2 * k)
            (show TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint V) from
              TopCat.ofHom (Point.continuousMap r))
            (rationalFundamentalClass k Y)) =
      (TopPair.singularHomologyMap (TopPair.ofSubsetMap σ (B := ({0}ᶜ : Set (Fin k → ℂ)))
        (B' := ({Point.map a z}ᶜ : Set (ComplexPoint V))) (fun t ht h0 => ht ((hσp t).1 h0)))
          𝔸 (2 * k)).hom (S k) := by
    let rTop : TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint V) :=
      TopCat.ofHom (Point.continuousMap r)
    have hrm : Set.MapsTo rTop ({Point.map b z}ᶜ : Set (ComplexPoint Y))
        ({Point.map a z}ᶜ : Set (ComplexPoint V)) := fun y hy h0 => hy (hfiber y h0)
    let R : pointComplementPair (Point.map b z) ⟶ pointComplementPair (Point.map a z) :=
      TopPair.ofSubsetMap rTop hrm
    let M := chartModelEmbedding k ψ (Point.map b z) hbψ
    have hMs : M.source = Set.univ := chartModelEmbedding_source k ψ (Point.map b z) hbψ
    let F₁' : TopCat.of (Fin k → ℂ) ⟶ TopCat.of (ComplexPoint V) :=
      TopCat.ofHom ⟨fun y => Point.map r (M y),
        (Point.continuous_map r).comp (M.isOpenEmbedding hMs).continuous⟩
    obtain ⟨a₃, ha₃c, ha₃0, -, -, ha₃⟩ := capLocalization_univBall (ψ (Point.map b z))
      (chartRadius k ψ (Point.map b z) hbψ) (chartRadius_pos k ψ (Point.map b z) hbψ)
    let G : (Fin k → ℂ) → ComplexPoint V := fun v => Point.map a (ζ.symm (ζ z + v))
    have htarget : ∀ y, ζ z + a₃ y • y ∈ ζ.target := by
      intro y
      refine hψt ?_
      rw [← hψb, ← ha₃]
      refine ball_chartRadius_subset k ψ (Point.map b z) hbψ ?_
      rw [← OpenPartialHomeomorph.univBall_target (ψ (Point.map b z))
        (chartRadius_pos k ψ (Point.map b z) hbψ)]
      exact (OpenPartialHomeomorph.univBall _ _).map_source (by simp)
    have hF₁G : ∀ y : Fin k → ℂ, F₁' y = G (a₃ y • y) := by
      intro y
      change Point.map r (ψ.symm (OpenPartialHomeomorph.univBall (ψ (Point.map b z))
        (chartRadius k ψ (Point.map b z) hbψ) y)) = _
      rw [ha₃, hψsymm, hrb, hψb]
    have hζ0 : ∀ v, ζ z + v ∈ ζ.target → (G v = Point.map a z ↔ v = 0) := by
      intro v hv
      constructor
      · intro h0
        have h1 : ζ.symm (ζ z + v) = ζ.symm (ζ z) := (ha h0).trans (ζ.left_inv hz).symm
        exact add_eq_left.1 (ζ.symm.injOn hv (ζ.map_source hz) h1)
      · intro h0
        change Point.map a (ζ.symm (ζ z + v)) = _
        rw [h0, add_zero, ζ.left_inv hz]
    have hF₁p : ∀ y : Fin k → ℂ, F₁' y = Point.map a z ↔ y = 0 := by
      intro y
      rw [hF₁G, hζ0 _ (htarget y), smul_eq_zero]
      exact or_iff_right (ha₃0 y).ne'
    have hF₁m : Set.MapsTo F₁' ({0}ᶜ : Set (Fin k → ℂ))
        ({Point.map a z}ᶜ : Set (ComplexPoint V)) := fun y hy h0 => hy ((hF₁p y).1 h0)
    have hopen : IsOpen {v : Fin k → ℂ | ζ z + v ∈ ζ.target} :=
      ζ.open_target.preimage (continuous_const.add continuous_id)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 (by
      change ζ z + 0 ∈ ζ.target
      rw [add_zero]
      exact ζ.map_source hz)
    have hG : ContinuousOn G (ball 0 δ) := by
      refine (Point.continuous_map a).comp_continuousOn ?_
      exact ζ.continuousOn_symm.comp (continuous_const.add continuous_id).continuousOn hball
    have hGp : ∀ v ∈ ball (0 : Fin k → ℂ) δ, G v = Point.map a z ↔ v = 0 := fun v hv =>
      hζ0 v (hball hv)
    let c₂ : (Fin k → ℂ) → ℝ := fun t => a₁ (t, 0)
    have hc₂ : Continuous c₂ := ha₁c.comp (continuous_id.prodMk continuous_const)
    have hσG : ∀ᶠ t in 𝓝 (0 : Fin k → ℂ), σ t = G (c₂ t • t) := by
      let w : (Fin k → ℂ) → ComplexPoint Z := fun t => ζ.symm (ζ z + c₂ t • t)
      have hu : ContinuousAt (fun t : Fin k → ℂ => ζ z + c₂ t • t) 0 :=
        (continuous_const.add (hc₂.smul continuous_id)).continuousAt
      have hu0 : ζ z + c₂ 0 • (0 : Fin k → ℂ) = ζ z := by rw [smul_zero, add_zero]
      have hwt : Filter.Tendsto w (𝓝 0) (𝓝 z) := by
        have h1 : Filter.Tendsto (fun t : Fin k → ℂ => ζ z + c₂ t • t) (𝓝 0) (𝓝 (ζ z)) := by
          have h2 := hu.tendsto
          rwa [hu0] at h2
        have h3 := (ζ.continuousAt_symm (ζ.map_source hz)).tendsto
        rw [ζ.left_inv hz] at h3
        exact h3.comp h1
      have hmemt : ∀ᶠ t in 𝓝 (0 : Fin k → ℂ), ζ z + c₂ t • t ∈ ζ.target := by
        refine hu.preimage_mem_nhds (ζ.open_target.mem_nhds ?_)
        rw [hu0]
        exact ζ.map_source hz
      have hsrc : ∀ᶠ x in 𝓝 z, Point.map q x ∈ std.source :=
        (Point.continuous_map q).continuousAt.preimage_mem_nhds (std.open_source.mem_nhds hxstd)
      filter_upwards [hmemt, hwt.eventually
        ((capLocalization_flattening_support U Z q k (k + 1) z).and hsrc)] with t ht hw
      have h4 : std (Point.map q (w t)) = std x₀ + c₂ t • ((t, 0) :
          (Fin k → ℂ) × (Fin (k + 1 - k) → ℂ)) := by
        rw [hw.1, hstdx, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
        exact congrArg (·, (0 : Fin (k + 1 - k) → ℂ)) (ζ.right_inv ht)
      have h5 : (h (t, 0)).1 = Point.map q (w t) := by
        rw [hh]
        change std.symm (std x₀ + c₂ t • (t, 0)) = _
        rw [← h4]
        exact std.left_inv hw.2
      have h6 : zt t = w t := hqemb.injective ((hzt t).trans h5)
      rw [hσ, h6]
    have hgerm := capLocalization_germ (M := TopCat.of (ComplexPoint V)) (Point.map a z) F₁' σ
      hF₁p hσp G δ hδ hG hGp a₃ c₂ ha₃c hc₂ ha₃0 (fun _ => ha₁0 _)
      (Filter.Eventually.of_forall hF₁G) hσG hF₁m (fun t ht h0 => ht ((hσp t).1 h0)) (2 * k)
    rw [← hgerm]
    have hMp : chartModelEmbeddingPair k ψ (Point.map b z) hbψ ≫ R =
        TopPair.ofSubsetMap F₁' hF₁m := by
      apply TopPair.hom_ext_of_fst
      rw [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
      rfl
    rw [← hMp, TopPair.singularHomologyMap_comp (chartModelEmbeddingPair k ψ (Point.map b z) hbψ)
      𝔸]
    have hnat := ConcreteCategory.congr_hom
      (TopPair.singularHomologyπ_naturality R 𝔸 (2 * k)) (rationalFundamentalClass k Y)
    refine Eq.trans ?_ (congrArg (fun t => (TopPair.singularHomologyMap R 𝔸 (2 * k)).hom t)
      hfundY)
    refine Eq.trans ?_ hnat
    dsimp only [R]
    rw [TopPair.ofSubsetMap_fst]
    rfl
  refine ⟨g, σ, τ, hgemb, hσ0, ?_, ?_, ?_, hν, ⟨hgm, ?_⟩, ⟨hσm, ?_⟩⟩
  · intro w
    rw [hg, hpreimage, hmem, hsw]
    exact ε.map_eq_zero_iff
  · intro t
    rw [hgt, map_zero, hiσ]
  · intro v
    have h1 : fst (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ))
        (lift (𝟙 (TopCat.of (Fin 1 → ℂ)))
          (TopCat.ofHom (ContinuousMap.const (Fin 1 → ℂ) (0 : Fin k → ℂ))) v) = v :=
      ConcreteCategory.congr_hom (lift_fst (𝟙 (TopCat.of (Fin 1 → ℂ)))
        (TopCat.ofHom (ContinuousMap.const (Fin 1 → ℂ) (0 : Fin k → ℂ)))) v
    have h2 : snd (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ))
        (lift (𝟙 (TopCat.of (Fin 1 → ℂ)))
          (TopCat.ofHom (ContinuousMap.const (Fin 1 → ℂ) (0 : Fin k → ℂ))) v) = 0 :=
      ConcreteCategory.congr_hom (lift_snd (𝟙 (TopCat.of (Fin 1 → ℂ)))
        (TopCat.ofHom (ContinuousMap.const (Fin 1 → ℂ) (0 : Fin k → ℂ)))) v
    rw [hτ, hg, hsw, h1, h2]
    rfl
  · intro hn
    have hcross := capLocalization_classCross k hn κ hκ hκm
    have hmain : ∀ p' : ComplexPoint X, p' = p → ∀ (hm : Set.MapsTo g
          (fst (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) ⁻¹' ({0}ᶜ : Set (Fin 1 → ℂ)) ∪
            snd (TopCat.of (Fin 1 → ℂ)) (TopCat.of (Fin k → ℂ)) ⁻¹' ({0}ᶜ : Set (Fin k → ℂ)))
          ({p'}ᶜ : Set (ComplexPoint X))),
        ((TopPair.ofSubset (X := TopCat.of (ComplexPoint X))
            ({p'}ᶜ : Set (ComplexPoint X))).singularHomologyπ 𝔸 (2 * (k + 1))).hom
              (rationalFundamentalClass (k + 1) X) =
          (TopPair.singularHomologyMap (TopPair.ofSubsetMap g hm) 𝔸 (2 * (k + 1))).hom
            ((TopPair.singularHomologyCoefficientMap (λ_ 𝔸).hom _ (2 * (k + 1))).hom
              ((TopCat.singularHomologyCrossRelPair (TopCat.of (Fin 1 → ℂ))
                  (TopCat.of (Fin k → ℂ)) ({0}ᶜ : Set _) ({0}ᶜ : Set _) 𝔸 𝔸 2 (2 * k)
                  (2 * (k + 1)) hn).hom
                ((S 1 : ((TopPair.ofSubset (X := TopCat.of (Fin 1 → ℂ))
                    ({0}ᶜ : Set _)).singularHomology 𝔸 2 : ModuleCat.{0} ℚ)) ⊗ₜ[ℚ]
                  (S k : ((TopPair.ofSubset (X := TopCat.of (Fin k → ℂ))
                    ({0}ᶜ : Set _)).singularHomology 𝔸 (2 * k) : ModuleCat.{0} ℚ))))) := by
      intro p' hp' hm
      subst hp'
      refine hX.trans ((congrArg (fun t => (TopPair.singularHomologyMap
        (TopPair.ofSubsetMap F₁ (B := ({0}ᶜ : Set (Fin (k + 1) → ℂ)))
          (B' := ({p}ᶜ : Set (ComplexPoint X))) (fun y hy h0 => hy ((hF₁p y).1 h0)))
            𝔸 (2 * (k + 1))).hom t) hcross.symm).trans ?_)
      have hcomp' : TopPair.ofSubsetMap κ hκm ≫
            TopPair.ofSubsetMap F₁ (B := ({0}ᶜ : Set (Fin (k + 1) → ℂ)))
              (B' := ({p}ᶜ : Set (ComplexPoint X))) (fun y hy h0 => hy ((hF₁p y).1 h0)) =
          TopPair.ofSubsetMap g hm := by
        apply TopPair.hom_ext_of_fst
        rw [TopPair.Hom.fst_comp]
        erw [TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
        ext w : 1
        change Point.map j (h (L.symm (L (swap w)))).1 = Point.map j (h (swap w)).1
        rw [ContinuousLinearEquiv.symm_apply_apply]
      rw [← hcomp', TopPair.singularHomologyMap_comp (TopPair.ofSubsetMap κ hκm) 𝔸]
      rfl
    exact hmain _ hp hgm
  · have hmain : ∀ p' : ComplexPoint V, p' = Point.map a z → ∀ (hm : Set.MapsTo σ
          ({0}ᶜ : Set (Fin k → ℂ)) ({p'}ᶜ : Set (ComplexPoint V))),
        ((TopPair.ofSubset (X := TopCat.of (ComplexPoint V))
            ({p'}ᶜ : Set (ComplexPoint V))).singularHomologyπ 𝔸 (2 * k)).hom
              (homologyMap ℚ (2 * k)
                (show TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint V) from
                  TopCat.ofHom (Point.continuousMap r))
                (rationalFundamentalClass k Y)) =
          (TopPair.singularHomologyMap (TopPair.ofSubsetMap σ hm) 𝔸 (2 * k)).hom
            (S k : ((TopPair.ofSubset (X := TopCat.of (Fin k → ℂ))
              ({0}ᶜ : Set _)).singularHomology 𝔸 (2 * k) : ModuleCat.{0} ℚ)) := by
      intro p' hp' hm
      subst hp'
      exact hY
    exact hmain _ hσ0 hσm

end HodgeAtoms
