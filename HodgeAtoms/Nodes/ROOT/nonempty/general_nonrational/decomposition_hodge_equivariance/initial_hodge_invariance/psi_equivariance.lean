module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.«def».iritani.initial_slice_columns
public import Mathlib.RingTheory.LaurentSeries

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp_eq_of_apply
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.basis_class
import TauCeti.LinearAlgebra.Finsupp.VectorSpace

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open scoped Classical

namespace HodgeAtoms

set_option cleanup.letToHave false

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

private theorem initialPsiEquivarianceAux
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    {ιX ιZ : ℕ → Type}
    (bX : ∀ d, Module.Basis (ιX d) ℂ ((TopCat.of (ComplexPoint X.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d))
    (bZ : ∀ d, Module.Basis (ιZ d) ℂ ((TopCat.of (ComplexPoint
      (Over.mk (I.subschemeι ≫ X.over.hom)))).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d))
    [Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [Fintype (Σ d, ιX d)] [Fintype (Σ d, ιZ d)] :
    let cn := masterCenterNormalData X I r hr codimension
    let YB := Over.mk (I.blowUpπ ≫ X.over.hom)
    letI : IsProjective X.over.hom := X.projective
    letI : SmoothOfRelativeDimension n YB.hom :=
      smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
    letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
    letI : IsProjective YB.hom := cn.2.2.2.2.2.2.2.2.2.2.2.1
    let HB := smoothProjectiveBettiHodgeStructure YB
    let VB := ⨁ d : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint YB)) d : Type)
    letI : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
    let dec := blowupDecompositionMap X.over.hom n r I hr hrn
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let decX := dec ∘ₗ LinearMap.inl ℚ _ _
    let embedX (v : HX) :=
      decX.baseChange ℂ ((eulerBettiComparison X).symm
        ((complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm v))
    let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
    let TC := TopCat.of (ComplexPoint cn.1.over)
    let TZ := TopCat.of (ComplexPoint YZ)
    let VC := ⨁ d : ℕ, (Cohomology ℚ TC d : Type)
    let VZ := ⨁ d : ℕ, (Cohomology ℚ TZ d : Type)
    let isoZ : TZ ⟶ TC := TopCat.ofHom (Point.continuousMap cn.2.1.inv)
    let pullZ : VC →ₗ[ℚ] VZ := DirectSum.lmap fun d => cohomologyMap ℚ d isoZ
    let decZ (l : Fin (r - 1)) :=
      dec ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.single ℚ _ l ∘ₗ pullZ
    let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let embedZ (l : Fin (r - 1)) (v : HC) :=
      (decZ l).baseChange ℂ ((eulerBettiComparison cn.1).symm ((complexBettiToTauCeti TC).symm v))
    let K := (Σ d, ιX d) ⊕ (Σ d, Fin (r - 1) × ιZ d)
    let basisClass : K → ℂ ⊗[ℚ] VB := Sum.elim
      (fun i => embedX (DirectSum.of _ i.1 (bX i.1 i.2)))
      (fun i => embedZ i.2.1 (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (DirectSum.of _ i.1 (bZ i.1 i.2.2))))
    let action := hodgeGroupComplexPointActionHom VB HB
    ∀ pt, ∃ b : Module.Basis K ℂ (ℂ ⊗[ℚ] VB),
      (∀ i, b i = basisClass i) ∧
      ∃ U : Matrix K K ℂ,
        (∀ i, action pt (basisClass i) = ∑ j : K, U j i • basisClass j) ∧
        (∀ a : Σ d, Fin (r - 1) × ιZ d, ∀ i : Σ d, ιX d, U (.inr a) (.inl i) = 0) ∧
        (∀ a : Σ d, ιX d, ∀ i : Σ d, Fin (r - 1) × ιZ d, U (.inl a) (.inr i) = 0) ∧
        (∀ (d' : ℕ) (l' : Fin (r - 1)) (z' : ιZ d') (d : ℕ) (l : Fin (r - 1)) (z : ιZ d),
          l' ≠ l → U (.inr ⟨d', l', z'⟩) (.inr ⟨d, l, z⟩) = 0) ∧
        (∀ x : HX, embedX x = ∑ i : Σ d, ιX d, (bX i.1).repr (x i.1) i.2 • basisClass (.inl i)) ∧
        (∀ (x : HX) (i : Σ d, ιX d), b.repr (embedX x) (.inl i) = (bX i.1).repr (x i.1) i.2) ∧
        (∀ (x : HX) (i : Σ d, Fin (r - 1) × ιZ d), b.repr (embedX x) (.inr i) = 0) ∧
        (∀ (l : Fin (r - 1)) (y : HC),
          embedZ l y = ∑ i : Σ d, ιZ d,
            (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) y) i.1) i.2 •
              basisClass (.inr ⟨i.1, l, i.2⟩)) ∧
        (∀ (l : Fin (r - 1)) (y : HC) (i : Σ d, ιX d), b.repr (embedZ l y) (.inl i) = 0) ∧
        (∀ (l : Fin (r - 1)) (y : HC) (d : ℕ) (l' : Fin (r - 1)) (i : ιZ d),
          b.repr (embedZ l y) (.inr ⟨d, l', i⟩) =
            if l' = l then
              (bZ d).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) y) d) i
            else 0) ∧
        (∀ j i : K, U j i = b.repr (action pt (basisClass i)) j) := by
  -- The statement's leading `let`s are binders in the type. Consume them
  -- (one hierarchy, definitionally the statement's copies); the `∀ pt`
  -- binder comes last.
  intro cn YB HB VB dec HX decX embedX YZ TC TZ VC VZ isoZ pullZ decZ HC embedZ
    K basisClass action pt
  letI : IsProjective X.over.hom := X.projective
  letI : Smooth X.over.hom := SmoothOfRelativeDimension.smooth (n := n) (f := X.over.hom)
  letI : SmoothOfRelativeDimension n YB.hom :=
    smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
  letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
  letI : IsProjective YB.hom := cn.2.2.2.2.2.2.2.2.2.2.2.1
  letI : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
  letI : FiniteDimensional ℚ (⨁ d : ℕ,
      (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk X.over.hom))) d : Type)) :=
    (componentwiseBettiHodgeFacts X.over).1
  letI : FiniteDimensional ℚ VC := (componentwiseBettiHodgeFacts cn.1.over).1
  letI : LinearOrder K := LinearOrder.lift' (Fintype.equivFin K) (Fintype.equivFin K).injective
  obtain ⟨b, hb, hptAll⟩ := birkhoffBasis X I n r hr hrn codimension bX bZ
  have hb' : ∀ i : K, b i = basisClass i := hb
  obtain ⟨χX, χZ, -, -, hpresAll⟩ := (blowupHodgeAction X.over.hom n r I hr hrn).2.2
  -- Linearity of `embedX` and `embedZ`.
  let embedXLin : HX →ₗ[ℂ] (ℂ ⊗[ℚ] VB) :=
    (decX.baseChange ℂ).comp
      ((eulerBettiComparison X).symm.toLinearMap.comp
        (complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm.toLinearMap)
  have hembedXLin : ∀ v : HX, embedXLin v = embedX v := fun _ => rfl
  let embedZLin (l : Fin (r - 1)) : HC →ₗ[ℂ] (ℂ ⊗[ℚ] VB) :=
    ((decZ l).baseChange ℂ).comp
      ((eulerBettiComparison cn.1).symm.toLinearMap.comp
        (complexBettiToTauCeti TC).symm.toLinearMap)
  have hembedZLin : ∀ (l : Fin (r - 1)) (v : HC), embedZLin l v = embedZ l v := fun _ _ => rfl
  -- Pullback cancellation on `cn.2.1`.
  let isoTCZ : TC ≅ TZ := TopCat.isoOfHomeo (Point.isoMapHomeomorph cn.2.1)
  have hpull_hom_inv : ∀ y : HC,
      ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) y) = y := by
    intro y
    apply ordinaryPullback_comp_eq_of_apply
    intro z
    exact congrArg (fun f : TC ⟶ TC => f z) isoTCZ.hom_inv_id
  -- Expansion of `embedX` and `embedZ` in `basisClass` / `b`.
  have hembedX_sum : ∀ x : HX,
      embedX x = ∑ i : Σ d, ιX d, (bX i.1).repr (x i.1) i.2 • basisClass (.inl i) := by
    intro x
    let bHX := DFinsupp.basis bX
    have hx : ∑ i : Σ d, ιX d, (bX i.1).repr (x i.1) i.2 • DirectSum.of _ i.1 (bX i.1 i.2) = x := by
      conv_rhs => rw [← bHX.sum_repr x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [DFinsupp.basis_repr bX x i, DFinsupp.basis_apply bX i]
      rfl
    conv_lhs => rw [← hx, ← hembedXLin]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hembedXLin]
    rfl
  have hembedX_repr_inl : ∀ (x : HX) (i : Σ d, ιX d),
      b.repr (embedX x) (.inl i) = (bX i.1).repr (x i.1) i.2 := by
    intro x i
    rw [hembedX_sum x, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · rw [← hb' (.inl i), map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    · intro j _ hji
      rw [← hb' (.inl j), map_smul, b.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne (fun h => hji (Sum.inl.inj h).symm), smul_zero]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  have hembedX_repr_inr : ∀ (x : HX) (i : Σ d, Fin (r - 1) × ιZ d),
      b.repr (embedX x) (.inr i) = 0 := by
    intro x i
    rw [hembedX_sum x, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [← hb' (.inl j), map_smul, b.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne (by simp), smul_zero]
  have hembedZ_sum : ∀ (l : Fin (r - 1)) (y : HC),
      embedZ l y = ∑ i : Σ d, ιZ d,
        (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) y) i.1) i.2 •
          basisClass (.inr ⟨i.1, l, i.2⟩) := by
    intro l y
    let z := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) y
    let bHZ := DFinsupp.basis bZ
    have hz : ∑ i : Σ d, ιZ d, (bZ i.1).repr (z i.1) i.2 • DirectSum.of _ i.1 (bZ i.1 i.2) = z := by
      conv_rhs => rw [← bHZ.sum_repr z]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [DFinsupp.basis_repr bZ z i, DFinsupp.basis_apply bZ i]
      rfl
    have hy : y = ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom) z :=
      (hpull_hom_inv y).symm
    conv_lhs => rw [hy, ← hz, ← hembedZLin]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, hembedZLin]
    rfl
  have hembedZ_repr_inl : ∀ (l : Fin (r - 1)) (y : HC) (i : Σ d, ιX d),
      b.repr (embedZ l y) (.inl i) = 0 := by
    intro l y i
    rw [hembedZ_sum l y, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [← hb' (.inr ⟨j.1, l, j.2⟩), map_smul, b.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne (by simp), smul_zero]
  have hembedZ_repr_inr : ∀ (l : Fin (r - 1)) (y : HC) (d : ℕ) (l' : Fin (r - 1)) (i : ιZ d),
      b.repr (embedZ l y) (.inr ⟨d, l', i⟩) =
        if l' = l then
          (bZ d).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) y) d) i
        else 0 := by
    intro l y d l' i
    rw [hembedZ_sum l y, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    by_cases hl : l' = l
    · subst hl
      rw [if_pos rfl]
      rw [Finset.sum_eq_single (⟨d, i⟩ : Σ d, ιZ d)]
      · rw [← hb' (.inr ⟨d, l', i⟩), map_smul, b.repr_self, Finsupp.smul_apply,
          Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · intro j _ hj
        rw [← hb' (.inr ⟨j.1, l', j.2⟩), map_smul, b.repr_self, Finsupp.smul_apply]
        have hne : (Sum.inr ⟨d, l', i⟩ : K) ≠ Sum.inr ⟨j.1, l', j.2⟩ := by
          intro h
          apply hj
          rcases j with ⟨dj, ij⟩
          have h1 : d = dj := congrArg Sigma.fst (Sum.inr.inj h)
          subst h1
          have h2 := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
          exact Sigma.ext rfl (heq_of_eq (Prod.mk.inj h2).2).symm
        rw [Finsupp.single_eq_of_ne hne, smul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [if_neg hl]
      apply Finset.sum_eq_zero
      intro j _
      rw [← hb' (.inr ⟨j.1, l, j.2⟩), map_smul, b.repr_self, Finsupp.smul_apply]
      have hne : (Sum.inr ⟨d, l', i⟩ : K) ≠ Sum.inr ⟨j.1, l, j.2⟩ := by
        intro h
        rcases j with ⟨dj, ij⟩
        have h1 : d = dj := congrArg Sigma.fst (Sum.inr.inj h)
        subst h1
        have h2 := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2
        exact hl (Prod.mk.inj h2).1
      rw [Finsupp.single_eq_of_ne hne, smul_zero]
  -- Left inverse for `pullZ`.
  let pullZInv : VZ →ₗ[ℚ] VC := DirectSum.lmap fun d => cohomologyMap ℚ d isoTCZ.hom
  have hpullZ_right : pullZ ∘ₗ pullZInv = LinearMap.id := by
    have hdeg : ∀ d : ℕ, cohomologyMap ℚ d isoZ ∘ₗ cohomologyMap ℚ d isoTCZ.hom = LinearMap.id := by
      intro d
      have hcat := AlgebraicTopology.Singular.cohomologyMap_comp ℚ d isoTCZ.inv isoTCZ.hom
      rw [isoTCZ.inv_hom_id, AlgebraicTopology.Singular.cohomologyMap_id] at hcat
      exact hcat.symm
    change DirectSum.lmap (fun d => cohomologyMap ℚ d isoZ) ∘ₗ
      DirectSum.lmap (fun d => cohomologyMap ℚ d isoTCZ.hom) = LinearMap.id
    rw [← DirectSum.lmap_comp, funext hdeg, DirectSum.lmap_id]
  have hpullZ_left : pullZInv ∘ₗ pullZ = LinearMap.id := by
    have hdeg : ∀ d : ℕ, cohomologyMap ℚ d isoTCZ.hom ∘ₗ cohomologyMap ℚ d isoZ =
        LinearMap.id := by
      intro d
      have hcat := AlgebraicTopology.Singular.cohomologyMap_comp ℚ d isoTCZ.hom isoTCZ.inv
      rw [isoTCZ.hom_inv_id, AlgebraicTopology.Singular.cohomologyMap_id] at hcat
      exact hcat.symm
    change DirectSum.lmap (fun d => cohomologyMap ℚ d isoTCZ.hom) ∘ₗ
      DirectSum.lmap (fun d => cohomologyMap ℚ d isoZ) = LinearMap.id
    rw [← DirectSum.lmap_comp, funext hdeg, DirectSum.lmap_id]
  let pullZEquiv : VC ≃ₗ[ℚ] VZ := LinearEquiv.ofLinear pullZ pullZInv hpullZ_right hpullZ_left
  letI : FiniteDimensional ℚ VZ := LinearEquiv.finiteDimensional pullZEquiv
  clear hpull_hom_inv
  -- Now prove for each complex point `pt` (introduced with the `let`-binders).
  obtain ⟨U, hUaction, -, -⟩ := hptAll pt
  obtain ⟨hBlockX, hBlockZ, -, -, -, -, -⟩ := hpresAll pt
  clear hptAll hpresAll
  have hU_eq : ∀ j i : K, U j i = b.repr (action pt (basisClass i)) j := by
    intro j i
    rw [hUaction i, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · rw [← hb j, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    · intro k _ hkj
      rw [← hb k, map_smul, b.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne (Ne.symm hkj), smul_zero]
    · intro hj; exact (hj (Finset.mem_univ _)).elim
  -- Block-diagonality of `U`.
  have hU_inr_inl : ∀ (a : Σ d, Fin (r - 1) × ιZ d) (i : Σ d, ιX d),
      U (.inr a) (.inl i) = 0 := by
    intro a i
    rw [hU_eq]
    let ηc : ℂ ⊗[ℚ] (⨁ d : ℕ, Cohomology ℚ (TopCat.of (ComplexPoint X.over)) d) :=
      (eulerBettiComparison X).symm
        ((complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm
          (DirectSum.of _ i.1 (bX i.1 i.2)))
    have hact : action pt (basisClass (.inl i)) =
        decX.baseChange ℂ
          (hodgeGroupComplexPointActionHom _ _ (pt ≫ (Grp.forget _).map χX) ηc) :=
      LinearMap.congr_fun hBlockX ηc
    let x : HX := complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))
      (eulerBettiComparison X
        (hodgeGroupComplexPointActionHom _ _ (pt ≫ (Grp.forget _).map χX) ηc))
    have hx : embedX x = action pt (basisClass (.inl i)) := by
      rw [hact]
      dsimp only [embedX, x]
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    rw [← hx, hembedX_repr_inr]
  have hact_inr : ∀ (d : ℕ) (l : Fin (r - 1)) (z : ιZ d),
      ∃ y : HC, embedZ l y = action pt (basisClass (.inr ⟨d, l, z⟩)) := by
    intro d l z
    let ηc : ℂ ⊗[ℚ] VC :=
      (eulerBettiComparison cn.1).symm
        ((complexBettiToTauCeti TC).symm
          (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
            (DirectSum.of _ d (bZ d z))))
    have hsplit : basisClass (.inr ⟨d, l, z⟩) =
        (dec ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.single ℚ _ l).baseChange ℂ
          (pullZ.baseChange ℂ ηc) := by
      show (decZ l).baseChange ℂ ηc = _
      simp only [decZ, LinearMap.baseChange_comp, LinearMap.comp_apply]
    have hact : action pt (basisClass (.inr ⟨d, l, z⟩)) =
        (dec ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.single ℚ _ l).baseChange ℂ
          (hodgeGroupComplexPointActionHom _ _ (pt ≫ (Grp.forget _).map χZ)
            (pullZ.baseChange ℂ ηc)) := by
      rw [hsplit]
      exact LinearMap.congr_fun (hBlockZ l) (pullZ.baseChange ℂ ηc)
    let w : ℂ ⊗[ℚ] VC := pullZInv.baseChange ℂ
      (hodgeGroupComplexPointActionHom _ _ (pt ≫ (Grp.forget _).map χZ)
        (pullZ.baseChange ℂ ηc))
    let y : HC := complexBettiToTauCeti TC (eulerBettiComparison cn.1 w)
    refine ⟨y, ?_⟩
    rw [hact]
    dsimp only [embedZ, y]
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    simp only [decZ, LinearMap.baseChange_comp, LinearMap.comp_apply]
    congr 1
    have hcancel : (LinearMap.baseChange ℂ pullZ) ∘ₗ (LinearMap.baseChange ℂ pullZInv)
        = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hpullZ_right, LinearMap.baseChange_id]
    dsimp only [w]
    rw [← LinearMap.comp_apply (f := LinearMap.baseChange ℂ pullZ)
        (g := LinearMap.baseChange ℂ pullZInv), hcancel, LinearMap.id_apply]
  have hU_inl_inr : ∀ (a : Σ d, ιX d) (i : Σ d, Fin (r - 1) × ιZ d),
      U (.inl a) (.inr i) = 0 := by
    intro a ⟨d, l, z⟩
    rw [hU_eq]
    obtain ⟨y, hy⟩ := hact_inr d l z
    rw [← hy, hembedZ_repr_inl]
  have hU_inr_inr_ne : ∀ (d' : ℕ) (l' : Fin (r - 1)) (z' : ιZ d')
      (d : ℕ) (l : Fin (r - 1)) (z : ιZ d), l' ≠ l →
      U (.inr ⟨d', l', z'⟩) (.inr ⟨d, l, z⟩) = 0 := by
    intro d' l' z' d l z hne
    rw [hU_eq]
    obtain ⟨y, hy⟩ := hact_inr d l z
    rw [← hy, hembedZ_repr_inr, if_neg hne]
  clear hact_inr
  exact ⟨b, hb, U, hUaction, hU_inr_inl, hU_inl_inr, hU_inr_inr_ne,
    hembedX_sum, hembedX_repr_inl, hembedX_repr_inr,
    hembedZ_sum, hembedZ_repr_inl, hembedZ_repr_inr, hU_eq⟩

private theorem initialPsiCommAbstract
    {A : Type} {r : ℕ} {ιZ : ℕ → Type}
    [Fintype (A ⊕ (Σ d, Fin (r - 1) × ιZ d))]
    [Fintype A] [Fintype (Σ d, ιZ d)] [Fintype (Σ d, Fin (r - 1) × ιZ d)]
    {W HX HC : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup HX] [Module ℂ HX] [AddCommGroup HC] [Module ℂ HC]
    (b : Module.Basis (A ⊕ (Σ d, Fin (r - 1) × ιZ d)) ℂ W)
    (act : W →ₗ[ℂ] W)
    (embedX : HX →ₗ[ℂ] W)
    (embedZ : Fin (r - 1) → HC →ₗ[ℂ] W)
    (basisClass : A ⊕ (Σ d, Fin (r - 1) × ιZ d) → W)
    (U : Matrix (A ⊕ (Σ d, Fin (r - 1) × ιZ d)) (A ⊕ (Σ d, Fin (r - 1) × ιZ d)) ℂ)
    (hU_eq : ∀ j i, U j i = b.repr (act (basisClass i)) j)
    (hU_inl_inr : ∀ (a : A) (i : Σ d, Fin (r - 1) × ιZ d), U (.inl a) (.inr i) = 0)
    (hU_inr_inl : ∀ (a : Σ d, Fin (r - 1) × ιZ d) (i : A), U (.inr a) (.inl i) = 0)
    (hU_inr_inr_ne : ∀ (d' : ℕ) (l' : Fin (r - 1)) (z' : ιZ d')
      (d : ℕ) (l : Fin (r - 1)) (z : ιZ d),
      l' ≠ l → U (.inr ⟨d', l', z'⟩) (.inr ⟨d, l, z⟩) = 0)
    (B : (A ⊕ (Σ d, Fin (r - 1) × ιZ d)) → ℤ → ℕ → HX)
    (C : Fin (r - 1) → (A ⊕ (Σ d, Fin (r - 1) × ιZ d)) → ℤ → ℕ → HC)
    (Ψ : Matrix (A ⊕ (Σ d, Fin (r - 1) × ιZ d)) (A ⊕ (Σ d, Fin (r - 1) × ιZ d))
      (LaurentSeries (Polynomial ℂ)))
    (hΨinl_sum : ∀ j k m,
      embedX (B j k m) = ∑ i : A, (((Ψ (.inl i) j).coeff k).coeff m) • basisClass (.inl i))
    (hΨinl_repr : ∀ j k m (i : A),
      b.repr (embedX (B j k m)) (.inl i) = ((Ψ (.inl i) j).coeff k).coeff m)
    (hΨinr_sum : ∀ (l : Fin (r - 1)) j k m,
      embedZ l (C l j k m) = ∑ i : Σ d, ιZ d,
        (((Ψ (.inr ⟨i.1, l, i.2⟩) j).coeff k).coeff m) • basisClass (.inr ⟨i.1, l, i.2⟩))
    (hΨinr_repr : ∀ (l : Fin (r - 1)) j k m (d : ℕ) (i : ιZ d),
      b.repr (embedZ l (C l j k m)) (.inr ⟨d, l, i⟩) =
        ((Ψ (.inr ⟨d, l, i⟩) j).coeff k).coeff m)
    (hEqBase : ∀ j₀ k m,
      act (embedX (B j₀ k m)) = embedX (∑ x, U x j₀ • B x k m))
    (hEqCenter : ∀ (l' : Fin (r - 1)) j₀ k m,
      act (embedZ l' (C l' j₀ k m)) = embedZ l' (∑ x, U x j₀ • C l' x k m)) :
    let gMat := U.map (fun a => (HahnSeries.C (Polynomial.C a) : LaurentSeries (Polynomial ℂ)))
    gMat * Ψ = Ψ * gMat := by
  intro gMat
  have hsum_split : ∀ f : (A ⊕ (Σ d, Fin (r - 1) × ιZ d)) → ℂ,
      (∑ x, f x) = (∑ x : A, f (.inl x)) + (∑ x : Σ d, Fin (r - 1) × ιZ d, f (.inr x)) := by
    intro f
    have huniv : (Finset.univ : Finset (A ⊕ (Σ d, Fin (r - 1) × ιZ d))) =
        @Finset.univ (A ⊕ (Σ d, Fin (r - 1) × ιZ d))
          (instFintypeSum A (Σ d, Fin (r - 1) × ιZ d)) := by
      ext x; simp
    change (∑ x ∈ (Finset.univ : Finset (A ⊕ (Σ d, Fin (r - 1) × ιZ d))), f x) = _
    rw [huniv]
    exact @Fintype.sum_sum_type A (Σ d, Fin (r - 1) × ιZ d) ℂ _ _ _ f
  ext a j₀ k m
  have hlhs : (((gMat * Ψ) a j₀).coeff k).coeff m =
      ∑ x, U a x * (((Ψ x j₀).coeff k).coeff m) := by
    rw [Matrix.mul_apply, HahnSeries.coeff_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun x _ => ?_
    change ((HahnSeries.C (Polynomial.C (U a x)) * Ψ x j₀).coeff k).coeff m = _
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, Polynomial.coeff_C_mul]
  have hrhs : (((Ψ * gMat) a j₀).coeff k).coeff m =
      ∑ x, (((Ψ a x).coeff k).coeff m) * U x j₀ := by
    rw [Matrix.mul_apply, HahnSeries.coeff_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun x _ => ?_
    change ((Ψ a x * HahnSeries.C (Polynomial.C (U x j₀))).coeff k).coeff m = _
    rw [HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero, Polynomial.coeff_mul_C]
  rw [hlhs, hrhs]
  rcases a with i' | ⟨d', l', z'⟩
  · have hrepr := congrArg (fun w => b.repr w (.inl i')) (hEqBase j₀ k m)
    have hL : b.repr (act (embedX (B j₀ k m))) (.inl i') =
        ∑ x, U (.inl i') x * (((Ψ x j₀).coeff k).coeff m) := by
      rw [hΨinl_sum, map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, hsum_split]
      have hright0 : ∑ x : Σ d, Fin (r - 1) × ιZ d,
          U (.inl i') (.inr x) * (((Ψ (.inr x) j₀).coeff k).coeff m) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hU_inl_inr i' x, zero_mul]
      rw [hright0, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, ← hU_eq, mul_comm]
    have hR : b.repr (embedX (∑ x, U x j₀ • B x k m)) (.inl i') =
        ∑ x, (((Ψ (.inl i') x).coeff k).coeff m) * U x j₀ := by
      rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, hΨinl_repr, mul_comm]
    rw [← hL, ← hR]
    exact hrepr
  · have hrepr := congrArg (fun w => b.repr w (.inr ⟨d', l', z'⟩)) (hEqCenter l' j₀ k m)
    have hL : b.repr (act (embedZ l' (C l' j₀ k m))) (.inr ⟨d', l', z'⟩) =
        ∑ x, U (.inr ⟨d', l', z'⟩) x * (((Ψ x j₀).coeff k).coeff m) := by
      rw [hΨinr_sum, map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, hsum_split]
      have hleft0 : ∑ x : A,
          U (.inr ⟨d', l', z'⟩) (.inl x) * (((Ψ (.inl x) j₀).coeff k).coeff m) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hU_inr_inl ⟨d', l', z'⟩ x, zero_mul]
      rw [hleft0, zero_add]
      let φ : Fin (r - 1) × (Σ d, ιZ d) ≃ (Σ d, Fin (r - 1) × ιZ d) :=
        { toFun := fun p => ⟨p.2.1, p.1, p.2.2⟩
          invFun := fun p => (p.2.1, ⟨p.1, p.2.2⟩)
          left_inv := fun p => by rcases p with ⟨l, ⟨d, z⟩⟩; rfl
          right_inv := fun p => by rcases p with ⟨d, l, z⟩; rfl }
      rw [← Fintype.sum_equiv φ
        (fun p => U (.inr ⟨d', l', z'⟩) (.inr (φ p)) * (((Ψ (.inr (φ p)) j₀).coeff k).coeff m))
        _ (fun _ => rfl), Fintype.sum_prod_type]
      rw [Finset.sum_eq_single l']
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, ← hU_eq, mul_comm]
        rfl
      · intro l _ hll'
        apply Finset.sum_eq_zero
        intro ⟨d, z⟩ _
        simp only [φ, Equiv.coe_fn_mk]
        rw [hU_inr_inr_ne d' l' z' d l z (Ne.symm hll'), zero_mul]
      · intro hl'; exact (hl' (Finset.mem_univ _)).elim
    have hR : b.repr (embedZ l' (∑ x, U x j₀ • C l' x k m)) (.inr ⟨d', l', z'⟩) =
        ∑ x, (((Ψ (.inr ⟨d', l', z'⟩) x).coeff k).coeff m) * U x j₀ := by
      rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, hΨinr_repr, mul_comm]
    rw [← hL, ← hR]
    exact hrepr

/-- For every complex point `pt` of the blowup Hodge group, the Hodge action in the
decomposition basis `basisClass` is represented by a complex matrix `U` whose constant
Laurent-series lift commutes with both the initial column matrix `Ψ` and its `Ring.inverse`. -/
theorem initialPsiEquivariance
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    (ampleW : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ d, Module.Basis (ιX d) ℂ ((TopCat.of (ComplexPoint X.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d))
    (bZ : ∀ d, Module.Basis (ιZ d) ℂ ((TopCat.of (ComplexPoint
      (Over.mk (I.subschemeι ≫ X.over.hom)))).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d))
    (unitX : ∃ i, bX 0 i = (TopCat.of (ComplexPoint X.over)).singularCohomologyZeroOne (k := ℂ))
    (unitZ : ∃ i, bZ 0 i = (TopCat.of (ComplexPoint
      (Over.mk (I.subschemeι ≫ X.over.hom)))).singularCohomologyZeroOne (k := ℂ))
    [Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (one : Fin N) (hOne : frame.basis one = 1)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P)
    (B : ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) → ℤ →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
    (C : Fin (r - 1) → ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) → ℤ →
      Polynomial (OrdinaryCohomologyRing
        (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))
    (hBC : IritaniInitialSliceColumns X I r hr codimension g ampleW h bX bZ
      (unitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _))
      (unitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)) frame P B C)
    (Ψ : Matrix ((Σ d, ιX d) ⊕ (Σ d, Fin (r - 1) × ιZ d))
      ((Σ d, ιX d) ⊕ (Σ d, Fin (r - 1) × ιZ d)) (LaurentSeries (Polynomial ℂ)))
    (hΨinl : ∀ (i : Σ d, ιX d) (j : (Σ d, ιX d) ⊕ (Σ d, Fin (r - 1) × ιZ d)) (k : ℤ) (m : ℕ),
      ((Ψ (.inl i) j).coeff k).coeff m = (bX i.1).repr (((B j k).coeff m) i.1) i.2)
    (hΨinr : ∀ (i : Σ d, ιZ d) (l : Fin (r - 1))
      (j : (Σ d, ιX d) ⊕ (Σ d, Fin (r - 1) × ιZ d)) (k : ℤ) (m : ℕ),
      ((Ψ (.inr ⟨i.1, l, i.2⟩) j).coeff k).coeff m =
        (bZ i.1).repr ((ordinaryCohomologyPullback ℂ
          (Point.continuousMap (masterCenterNormalData X I r hr codimension).2.1.inv)
          ((C l j k).coeff m)) i.1) i.2)
    (hΨ_unit : IsUnit Ψ) :
    let cn := masterCenterNormalData X I r hr codimension
    let YB := Over.mk (I.blowUpπ ≫ X.over.hom)
    letI : IsProjective X.over.hom := X.projective
    letI : SmoothOfRelativeDimension n YB.hom :=
      smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
    letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
    letI : IsProjective YB.hom := cn.2.2.2.2.2.2.2.2.2.2.2.1
    let HB := smoothProjectiveBettiHodgeStructure YB
    let VB := ⨁ d : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint YB)) d : Type)
    letI : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
    let dec := blowupDecompositionMap X.over.hom n r I hr hrn
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let decX := dec ∘ₗ LinearMap.inl ℚ _ _
    let embedX (v : HX) :=
      decX.baseChange ℂ ((eulerBettiComparison X).symm
        ((complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm v))
    let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
    let TC := TopCat.of (ComplexPoint cn.1.over)
    let TZ := TopCat.of (ComplexPoint YZ)
    let VC := ⨁ d : ℕ, (Cohomology ℚ TC d : Type)
    let VZ := ⨁ d : ℕ, (Cohomology ℚ TZ d : Type)
    let isoZ : TZ ⟶ TC := TopCat.ofHom (Point.continuousMap cn.2.1.inv)
    let pullZ : VC →ₗ[ℚ] VZ := DirectSum.lmap fun d => cohomologyMap ℚ d isoZ
    let decZ (l : Fin (r - 1)) :=
      dec ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.single ℚ _ l ∘ₗ pullZ
    let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let embedZ (l : Fin (r - 1)) (v : HC) :=
      (decZ l).baseChange ℂ ((eulerBettiComparison cn.1).symm ((complexBettiToTauCeti TC).symm v))
    let K := (Σ d, ιX d) ⊕ (Σ d, Fin (r - 1) × ιZ d)
    let basisClass : K → ℂ ⊗[ℚ] VB := Sum.elim
      (fun i => embedX (DirectSum.of _ i.1 (bX i.1 i.2)))
      (fun i => embedZ i.2.1 (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (DirectSum.of _ i.1 (bZ i.1 i.2.2))))
    let action := hodgeGroupComplexPointActionHom VB HB
    ∀ pt, ∃ U : Matrix K K ℂ,
      (∀ i, action pt (basisClass i) = ∑ j : K, U j i • basisClass j) ∧
      let gMat := U.map (fun a => (HahnSeries.C (Polynomial.C a) : LaurentSeries (Polynomial ℂ)))
      gMat * Ψ = Ψ * gMat ∧ Ring.inverse Ψ * gMat = gMat * Ring.inverse Ψ := by
  -- The statement's leading `let`s are binders in the type. Consume them
  -- (one hierarchy, definitionally the statement's copies); the `∀ pt`
  -- binder comes last.
  intro cn YB HB VB dec HX decX embedX YZ TC TZ VC VZ isoZ pullZ decZ HC embedZ
    K basisClass action pt
  let : IsProjective X.over.hom := X.projective
  let : Smooth X.over.hom := SmoothOfRelativeDimension.smooth (n := n) (f := X.over.hom)
  let : SmoothOfRelativeDimension n YB.hom :=
    smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
  let : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
  let : IsProjective YB.hom := cn.2.2.2.2.2.2.2.2.2.2.2.1
  let : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
  let : FiniteDimensional ℚ (⨁ d : ℕ,
      (Cohomology ℚ (TopCat.of (ComplexPoint (Over.mk X.over.hom))) d : Type)) :=
    (componentwiseBettiHodgeFacts X.over).1
  let : FiniteDimensional ℚ VC := (componentwiseBettiHodgeFacts cn.1.over).1
  let : Fintype (Σ d, ιX d) :=
    Fintype.ofInjective (Sum.inl : (Σ d, ιX d) → K) Sum.inl_injective
  let : Fintype (Σ d, ιZ d) :=
    Fintype.ofInjective (fun i : Σ d, ιZ d => (Sum.inr ⟨i.1, ⟨0, by omega⟩, i.2⟩ : K))
      (fun a b hab => by cases a; cases b; cases hab; rfl)
  let : Fintype (Σ d, Fin (r - 1) × ιZ d) :=
    Fintype.ofInjective (Sum.inr : (Σ d, Fin (r - 1) × ιZ d) → K) Sum.inr_injective
  refine Exists.elim (initialPsiEquivarianceAux X I n r hr hrn codimension bX bZ pt) fun b hbU => ?_
  refine Exists.elim hbU.2 fun U hU => ?_
  have hUaction := hU.1
  have hU_inr_inl := hU.2.1
  have hU_inl_inr := hU.2.2.1
  have hU_inr_inr_ne := hU.2.2.2.1
  have hembedX_sum : ∀ x : HX,
      embedX x = ∑ i : Σ d, ιX d, (bX i.1).repr (x i.1) i.2 • basisClass (.inl i) :=
    hU.2.2.2.2.1
  have hembedX_repr_inl : ∀ (x : HX) (i : Σ d, ιX d),
      b.repr (embedX x) (.inl i) = (bX i.1).repr (x i.1) i.2 :=
    hU.2.2.2.2.2.1
  have hembedZ_sum : ∀ (l : Fin (r - 1)) (y : HC),
      embedZ l y = ∑ i : Σ d, ιZ d,
        (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) y) i.1) i.2 •
          basisClass (.inr ⟨i.1, l, i.2⟩) :=
    hU.2.2.2.2.2.2.2.1
  have hembedZ_repr_inr : ∀ (l : Fin (r - 1)) (y : HC) (d : ℕ) (l' : Fin (r - 1)) (i : ιZ d),
      b.repr (embedZ l y) (.inr ⟨d, l', i⟩) =
        if l' = l then
          (bZ d).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) y) d) i
        else 0 :=
    hU.2.2.2.2.2.2.2.2.2.1
  have hU_eq : ∀ j i : K, U j i = b.repr (action pt (basisClass i)) j :=
    hU.2.2.2.2.2.2.2.2.2.2
  have hEquiv := (initialComparisonEquivariant X I n r hr hrn codimension g h ampleW bX bZ
    unitX unitZ frame one hOne P hP).2.2 B C hBC
  clear hBC hP g h ampleW frame one hOne P unitX unitZ hbU hU
  let embedXLin : HX →ₗ[ℂ] (ℂ ⊗[ℚ] VB) :=
    (decX.baseChange ℂ).comp
      ((eulerBettiComparison X).symm.toLinearMap.comp
        (complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm.toLinearMap)
  let embedZLin (l : Fin (r - 1)) : HC →ₗ[ℂ] (ℂ ⊗[ℚ] VB) :=
    ((decZ l).baseChange ℂ).comp
      ((eulerBettiComparison cn.1).symm.toLinearMap.comp
        (complexBettiToTauCeti TC).symm.toLinearMap)
  have hEqPair : ∀ j₀ k m,
      (action pt (embedXLin ((B j₀ k).coeff m)) =
        embedXLin (∑ x : K, U x j₀ • (B x k).coeff m)) ∧
      (∀ l' : Fin (r - 1),
        action pt (embedZLin l' ((C l' j₀ k).coeff m)) =
          embedZLin l' (∑ x : K, U x j₀ • (C l' x k).coeff m)) := by
    intro j₀ k m
    let v : K →₀ ℂ := Finsupp.single j₀ (1 : ℂ)
    let v' : K →₀ ℂ := Finsupp.equivFunOnFinite.symm (fun x => U x j₀)
    have hdec_v : (v.sum fun i c => c • basisClass i) = basisClass j₀ := by
      dsimp only [v]
      rw [Finsupp.sum_single_index (h := fun i c => c • basisClass i)
        (zero_smul ℂ _), one_smul]
    have hdec_v' : (v'.sum fun i c => c • basisClass i) = ∑ x : K, U x j₀ • basisClass x := by
      rw [Finsupp.sum_fintype v' (fun i c => c • basisClass i)
        (fun _ => zero_smul ℂ _)]
      rfl
    have hpv : action pt (v.sum fun i c => c • basisClass i) =
        (v'.sum fun i c => c • basisClass i) := by
      rw [hdec_v, hdec_v']
      exact hUaction j₀
    have hpair := hEquiv pt v v' hpv k m
    refine ⟨?_, ?_⟩
    · have hEqBase := hpair.1
      have hbase_v : (v.sum fun i c => c • (B i k).coeff m) = (B j₀ k).coeff m := by
        dsimp only [v]
        rw [Finsupp.sum_single_index (h := fun i c => c • (B i k).coeff m)
          (zero_smul ℂ _), one_smul]
      have hbase_v' : (v'.sum fun i c => c • (B i k).coeff m) =
          ∑ x : K, U x j₀ • (B x k).coeff m := by
        rw [Finsupp.sum_fintype v' (fun i c => c • (B i k).coeff m)
          (fun _ => zero_smul ℂ _)]
        rfl
      dsimp only [] at hEqBase
      rw [hbase_v, hbase_v'] at hEqBase
      exact hEqBase
    · intro l'
      have hcen := hpair.2 l' l'
      have hcen_v : (v.sum fun i c => c • (C l' i k).coeff m) =
          (C l' j₀ k).coeff m := by
        dsimp only [v]
        rw [Finsupp.sum_single_index (h := fun i c => c • (C l' i k).coeff m)
          (zero_smul ℂ _), one_smul]
      have hcen_v' : (v'.sum fun i c => c • (C l' i k).coeff m) =
          ∑ x : K, U x j₀ • (C l' x k).coeff m := by
        rw [Finsupp.sum_fintype v' (fun i c => c • (C l' i k).coeff m)
          (fun _ => zero_smul ℂ _)]
        rfl
      dsimp only [] at hcen
      rw [hcen_v, hcen_v'] at hcen
      exact hcen
  have hΨinl_sum : ∀ j k m,
      embedXLin ((B j k).coeff m) =
        ∑ i : Σ d, ιX d, (((Ψ (.inl i) j).coeff k).coeff m) • basisClass (.inl i) := by
    intro j k m
    change embedX ((B j k).coeff m) = _
    rw [hembedX_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΨinl]
  have hΨinl_repr : ∀ j k m (i : Σ d, ιX d),
      b.repr (embedXLin ((B j k).coeff m)) (.inl i) = ((Ψ (.inl i) j).coeff k).coeff m := by
    intro j k m i
    change b.repr (embedX ((B j k).coeff m)) (.inl i) = _
    rw [hembedX_repr_inl, ← hΨinl]
  have hΨinr_sum : ∀ (l : Fin (r - 1)) j k m,
      embedZLin l ((C l j k).coeff m) =
        ∑ i : Σ d, ιZ d,
          (((Ψ (.inr ⟨i.1, l, i.2⟩) j).coeff k).coeff m) • basisClass (.inr ⟨i.1, l, i.2⟩) := by
    intro l j k m
    change embedZ l ((C l j k).coeff m) = _
    rw [hembedZ_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΨinr]
  have hΨinr_repr : ∀ (l : Fin (r - 1)) j k m (d : ℕ) (i : ιZ d),
      b.repr (embedZLin l ((C l j k).coeff m)) (.inr ⟨d, l, i⟩) =
        ((Ψ (.inr ⟨d, l, i⟩) j).coeff k).coeff m := by
    intro l j k m d i
    change b.repr (embedZ l ((C l j k).coeff m)) (.inr ⟨d, l, i⟩) = _
    rw [hembedZ_repr_inr]
    simp only [↓reduceIte]
    exact (hΨinr ⟨d, i⟩ l j k m).symm
  let gMat := U.map (fun a => (HahnSeries.C (Polynomial.C a) : LaurentSeries (Polynomial ℂ)))
  have hcomm : gMat * Ψ = Ψ * gMat :=
    initialPsiCommAbstract b (action pt) embedXLin embedZLin basisClass U
      hU_eq hU_inl_inr hU_inr_inl hU_inr_inr_ne
      (fun j k m => (B j k).coeff m) (fun l j k m => (C l j k).coeff m) Ψ
      hΨinl_sum hΨinl_repr hΨinr_sum hΨinr_repr
      (fun j₀ k m => (hEqPair j₀ k m).1)
      (fun l' j₀ k m => (hEqPair j₀ k m).2 l')
  refine ⟨U, hUaction, hcomm, ?_⟩
  calc Ring.inverse Ψ * gMat
      = Ring.inverse Ψ * (gMat * (Ψ * Ring.inverse Ψ)) := by
          rw [Ring.mul_inverse_cancel Ψ hΨ_unit, mul_one]
    _ = Ring.inverse Ψ * ((gMat * Ψ) * Ring.inverse Ψ) := by rw [mul_assoc]
    _ = Ring.inverse Ψ * ((Ψ * gMat) * Ring.inverse Ψ) := by rw [hcomm]
    _ = (Ring.inverse Ψ * Ψ) * (gMat * Ring.inverse Ψ) := by simp only [mul_assoc]
    _ = gMat * Ring.inverse Ψ := by rw [Ring.inverse_mul_cancel Ψ hΨ_unit, one_mul]

end HodgeAtoms
