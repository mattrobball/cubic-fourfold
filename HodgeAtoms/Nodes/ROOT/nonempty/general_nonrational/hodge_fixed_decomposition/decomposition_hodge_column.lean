module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.IsDecompositionIntertwining
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.blowupDecompositionComponents
public import Mathlib.Order.CompletePartialOrder
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.base_pullback_total_preserves
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.components.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.span_le_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped DirectSum TensorProduct
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

/-- The matrices `M_X`, `M_Z` through which a point of `Hod_X̃(ℂ)` acts on `H^*(X)`, `H^*(Z)` via
`dec` fix the Hodge classes: their columns at Hodge basis vectors are unit vectors. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.decomposition_hodge_column"]
theorem decomposition_hodge_column
    (X Z : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (n : ℕ) (hn : SmoothOfRelativeDimension n X.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)) (hrn : r ≤ n)
    {LXt LX LZ : ℕ}
    (φXt : Module.Basis (Fin (LXt + 1)) ℚ (⨁ k : ℕ,
      (Singular.Cohomology ℚ (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over)) k : Type)))
    (φX : Module.Basis (Fin (LX + 1)) ℚ (⨁ k : ℕ,
      (Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) k : Type)))
    (φZ : Module.Basis (Fin (LZ + 1)) ℚ (⨁ k : ℕ,
      (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) k : Type)))
    (SX : Finset (Fin (LX + 1))) (SZ : Finset (Fin (LZ + 1)))
    (hSX : ∀ i ∈ SX, (1 : ℂ) ⊗ₜ[ℚ] φX i ∈
      ⨆ p : ℤ, (smoothProjectiveBettiHodgeStructure X.over).piece (p, p))
    (hSZ : ∀ l ∈ SZ, (1 : ℂ) ⊗ₜ[ℚ] φZ l ∈
      ⨆ p : ℤ, (smoothProjectiveBettiHodgeStructure Z.over).piece (p, p))
    {M : Matrix (Fin (LXt + 1)) (Fin (LXt + 1)) ℂ}
    (hM : M ∈ @smoothProjectiveHodgeGroupMatrices
      (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over)) k : Type))
      _ _ (componentwiseBettiHodgeFacts (smoothCenterBlowupVariety X I r hr hcodim).over).1
      (smoothProjectiveBettiHodgeStructure (smoothCenterBlowupVariety X I r hr hcodim).over)
      (Fin (LXt + 1)) inferInstance inferInstance φXt)
    {MX : Matrix (Fin (LX + 1)) (Fin (LX + 1)) ℂ} {MZ : Matrix (Fin (LZ + 1)) (Fin (LZ + 1)) ℂ}
    (hint : IsDecompositionIntertwining φXt φX φZ
      (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).1
      (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).2 M MX MZ) :
    (∀ i ∈ SX, ∀ k, MX k i = if k = i then 1 else 0) ∧
      ∀ l ∈ SZ, ∀ k, MZ k l = if k = l then 1 else 0 := by
  let Xt := smoothCenterBlowupVariety X I r hr hcodim
  let DXt := smoothProjectiveBettiHodgeStructure Xt.over
  let DX := smoothProjectiveBettiHodgeStructure X.over
  let DZ := smoothProjectiveBettiHodgeStructure Z.over
  let HXt := ⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Xt.over)) k : Type)
  let HX := ⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) k : Type)
  let HZ := ⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) k : Type)
  have hneZ : Nonempty I.subscheme := by
    obtain ⟨p⟩ := (inferInstance : Nonempty Z.scheme)
    exact ⟨eZ.hom.left.base p⟩
  have hconnZ : ConnectedSpace I.subscheme := by
    let : Nonempty I.subscheme := hneZ
    let hhomeo : Z.scheme ≃ₜ I.subscheme :=
      TopCat.homeoOfIso (Scheme.forgetToTop.mapIso ((Over.forget _).mapIso eZ))
    exact hhomeo.surjective.connectedSpace hhomeo.continuous
  have hdimX : topologicalKrullDim X.scheme = (n : ℕ) :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension X.over.hom
  have hdimZ : topologicalKrullDim I.subscheme = ((n - r : ℕ) : ℕ) :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (I.subschemeι ≫ X.over.hom)
  have hcodim_krull : topologicalKrullDim X.scheme = topologicalKrullDim I.subscheme + r := by
    rw [hdimX, hdimZ]
    have hnr : (n - r) + r = n := Nat.sub_add_cancel hrn
    exact_mod_cast hnr.symm
  obtain ⟨hdec_bij, hdec_hodge⟩ :=
    blowupHodgeStructureIsomorphism X.over.hom n r I hr hrn hcodim_krull
  let ZO : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ X.over.hom)
  let BO : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.blowUpπ ≫ X.over.hom)
  let : Smooth ZO.hom := SmoothOfRelativeDimension.smooth (n := n - r) (f := I.subschemeι ≫ X.over.hom)
  let : IsProjective ZO.hom := closedSubscheme_isProjective ℂ X.over.hom I.subschemeι
  let : SmoothOfRelativeDimension n BO.hom := smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
  let : Smooth BO.hom := SmoothOfRelativeDimension.smooth (n := n) (f := BO.hom)
  let : IsProjective BO.hom := (blowup_projectivity (X := X.over) I).2
  let ezTop : TopCat.of (ComplexPoint ZO) ⟶ TopCat.of (ComplexPoint Z.over) :=
    TopCat.ofHom (Point.continuousMap eZ.inv)
  let ezTopInv : TopCat.of (ComplexPoint Z.over) ⟶ TopCat.of (ComplexPoint ZO) :=
    TopCat.ofHom (Point.continuousMap eZ.hom)
  have hez_left : ezTopInv ≫ ezTop = 𝟙 _ := by
    have h1 : ezTopInv ≫ ezTop = TopCat.ofHom (Point.continuousMap (eZ.hom ≫ eZ.inv)) := by
      ext1; rfl
    rw [h1, eZ.hom_inv_id]; ext1; rfl
  have hez_right : ezTop ≫ ezTopInv = 𝟙 _ := by
    have h1 : ezTop ≫ ezTopInv = TopCat.ofHom (Point.continuousMap (eZ.inv ≫ eZ.hom)) := by
      ext1; rfl
    rw [h1, eZ.inv_hom_id]; ext1; rfl
  let HZO := ⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint ZO)) k : Type)
  let toZO : HZ →ₗ[ℚ] HZO :=
    DirectSum.lmap (fun k => Singular.cohomologyMap ℚ k ezTop)
  let fromZO : HZO →ₗ[ℚ] HZ :=
    DirectSum.lmap (fun k => Singular.cohomologyMap ℚ k ezTopInv)
  have htoZO_left : ∀ u, fromZO (toZO u) = u := by
    intro u
    induction u using DirectSum.induction_on with
    | zero => simp
    | of k a =>
      dsimp only [fromZO, toZO]
      rw [DirectSum.lmap_of, DirectSum.lmap_of]
      have hmap : Singular.cohomologyMap ℚ k ezTopInv ∘ₗ Singular.cohomologyMap ℚ k ezTop = LinearMap.id := by
        rw [← Singular.cohomologyMap_comp, hez_left, Singular.cohomologyMap_id]
      have := congrArg (fun f => f a) hmap
      simpa [LinearMap.comp_apply, LinearMap.id_apply] using
        congrArg (DirectSum.of (fun m => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) m) k) this
    | add a b ha hb => simp [map_add, ha, hb]
  let blTop : TopCat.of (ComplexPoint Xt.over) ⟶ TopCat.of (ComplexPoint BO) :=
    TopCat.ofHom (Point.continuousMap (eqToHom (smoothCenterBlowupVariety_over X I r hr hcodim)))
  let blTopInv : TopCat.of (ComplexPoint BO) ⟶ TopCat.of (ComplexPoint Xt.over) :=
    TopCat.ofHom (Point.continuousMap (eqToHom (smoothCenterBlowupVariety_over X I r hr hcodim).symm))
  have hbl_left : blTopInv ≫ blTop = 𝟙 _ := by
    have h1 : blTopInv ≫ blTop = TopCat.ofHom (Point.continuousMap
        (eqToHom (smoothCenterBlowupVariety_over X I r hr hcodim).symm ≫
          eqToHom (smoothCenterBlowupVariety_over X I r hr hcodim))) := by
      ext1; rfl
    rw [h1, eqToHom_trans, eqToHom_refl]; ext1; rfl
  have hbl_right : blTop ≫ blTopInv = 𝟙 _ := by
    have h1 : blTop ≫ blTopInv = TopCat.ofHom (Point.continuousMap
        (eqToHom (smoothCenterBlowupVariety_over X I r hr hcodim) ≫
          eqToHom (smoothCenterBlowupVariety_over X I r hr hcodim).symm)) := by
      ext1; rfl
    rw [h1, eqToHom_trans, eqToHom_refl]; ext1; rfl
  let HBO := ⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint BO)) k : Type)
  let toXt : HBO →ₗ[ℚ] HXt :=
    DirectSum.lmap (fun k => Singular.cohomologyMap ℚ k blTop)
  let fromXt : HXt →ₗ[ℚ] HBO :=
    DirectSum.lmap (fun k => Singular.cohomologyMap ℚ k blTopInv)
  have htoXt_left : ∀ u, fromXt (toXt u) = u := by
    intro u
    induction u using DirectSum.induction_on with
    | zero => simp
    | of k a =>
      dsimp only [fromXt, toXt]
      rw [DirectSum.lmap_of, DirectSum.lmap_of]
      have hmap : Singular.cohomologyMap ℚ k blTopInv ∘ₗ Singular.cohomologyMap ℚ k blTop = LinearMap.id := by
        rw [← Singular.cohomologyMap_comp, hbl_left, Singular.cohomologyMap_id]
      have := congrArg (fun f => f a) hmap
      simpa [LinearMap.comp_apply, LinearMap.id_apply] using
        congrArg (DirectSum.of (fun m => Singular.Cohomology ℚ (TopCat.of (ComplexPoint BO)) m) k) this
    | add a b ha hb => simp [map_add, ha, hb]
  let dec := @blowupDecompositionMap _ X.over.hom n r hn _ I hnZ hr hrn
  let decX := (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).1
  let decZ := (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).2
  have hdecX_hodge : ∀ (pq : ℤ × ℤ) (x : ℂ ⊗[ℚ] HX), x ∈ DX.piece pq →
      decX.baseChange ℂ x ∈ DXt.piece pq := by
    intro pq x hx
    have h1' : dec.baseChange ℂ ((LinearMap.inl ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ x) ∈
        (smoothProjectiveBettiHodgeStructure BO).piece pq := by
      apply hdec_hodge pq ((LinearMap.inl ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ x)
      · have hid : (LinearMap.fst ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ
            ((LinearMap.inl ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ x) = x := by
          rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
          have : LinearMap.fst ℚ HX (Fin (r - 1) → HZO) ∘ₗ
              LinearMap.inl ℚ HX (Fin (r - 1) → HZO) = LinearMap.id := by
            apply LinearMap.ext; intro u; rfl
          rw [this, LinearMap.baseChange_id, LinearMap.id_apply]
        change (LinearMap.fst ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ
          ((LinearMap.inl ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ x) ∈ _
        rw [hid]
        exact hx
      · intro l
        have h0 : ((LinearMap.proj l ∘ₗ LinearMap.snd ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ)
            ((LinearMap.inl ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ x) = 0 := by
          rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
          have : (LinearMap.proj l ∘ₗ LinearMap.snd ℚ HX (Fin (r - 1) → HZO)) ∘ₗ
              LinearMap.inl ℚ HX (Fin (r - 1) → HZO) = 0 := by
            apply LinearMap.ext; intro u; rfl
          rw [this, LinearMap.baseChange_zero, LinearMap.zero_apply]
        change ((LinearMap.proj l ∘ₗ LinearMap.snd ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ)
          ((LinearMap.inl ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ x) ∈ _
        rw [h0]
        exact Submodule.zero_mem _
    have h2' := basePullbackTotalPreserves BO Xt.over
      (eqToHom (smoothCenterBlowupVariety_over X I r hr hcodim)) pq
      ⟨_, h1', rfl⟩
    have heq : decX.baseChange ℂ x =
        toXt.baseChange ℂ (dec.baseChange ℂ
          ((LinearMap.inl ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ x)) := by
      dsimp only [decX, blowupDecompositionComponents]
      rw [blowupDecompositionMapComponents_fst]
      simp only [LinearMap.baseChange_comp, LinearMap.comp_apply]
      rfl
    rw [heq]
    exact h2'
  have hdecZ_hodge : ∀ (l : Fin (r - 1)) (pq : ℤ × ℤ) (y : ℂ ⊗[ℚ] HZ), y ∈ DZ.piece pq →
      (decZ l).baseChange ℂ y ∈ DXt.piece (pq.1 + (l.val : ℤ) + 1, pq.2 + (l.val : ℤ) + 1) := by
    intro l pq y hy
    have hyZO : toZO.baseChange ℂ y ∈ (smoothProjectiveBettiHodgeStructure ZO).piece pq :=
      basePullbackTotalPreserves Z.over ZO eZ.inv pq ⟨y, hy, rfl⟩
    let pq' : ℤ × ℤ := (pq.1 + (l.val : ℤ) + 1, pq.2 + (l.val : ℤ) + 1)
    let ξ : ℂ ⊗[ℚ] (HX × (Fin (r - 1) → HZO)) :=
      ((LinearMap.inr ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ)
        (((LinearMap.single ℚ (fun _ : Fin (r - 1) => HZO) l).baseChange ℂ) (toZO.baseChange ℂ y))
    have h1' : dec.baseChange ℂ ξ ∈ (smoothProjectiveBettiHodgeStructure BO).piece pq' := by
      apply hdec_hodge pq' ξ
      · have h0 : (LinearMap.fst ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ ξ = 0 := by
          dsimp only [ξ]
          rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
          have : LinearMap.fst ℚ HX (Fin (r - 1) → HZO) ∘ₗ
              LinearMap.inr ℚ HX (Fin (r - 1) → HZO) = 0 := by
            apply LinearMap.ext; intro u; rfl
          rw [this, LinearMap.baseChange_zero, LinearMap.zero_apply]
        change (LinearMap.fst ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ ξ ∈ _
        rw [h0]
        exact Submodule.zero_mem _
      · intro l'
        by_cases hll : l' = l
        · subst hll
          have h1 : (LinearMap.proj l' ∘ₗ LinearMap.snd ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ ξ =
              toZO.baseChange ℂ y := by
            dsimp only [ξ]
            rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
              ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
            have : ((LinearMap.proj l' ∘ₗ LinearMap.snd ℚ HX (Fin (r - 1) → HZO)) ∘ₗ
                LinearMap.inr ℚ HX (Fin (r - 1) → HZO)) ∘ₗ
                LinearMap.single ℚ (fun _ : Fin (r - 1) => HZO) l' = LinearMap.id := by
              apply LinearMap.ext; intro u; simp
            rw [this, LinearMap.baseChange_id, LinearMap.id_apply]
          have h2 : (pq'.1 + (-(l'.val : ℤ) - 1), pq'.2 + (-(l'.val : ℤ) - 1)) = pq := by
            dsimp only [pq']
            ext <;> ring
          dsimp only
          change (LinearMap.proj l' ∘ₗ LinearMap.snd ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ ξ ∈
            (smoothProjectiveBettiHodgeStructure ZO).piece
              (pq'.1 + (-(l'.val : ℤ) - 1), pq'.2 + (-(l'.val : ℤ) - 1))
          rw [h1, h2]
          exact hyZO
        · have h0 : (LinearMap.proj l' ∘ₗ LinearMap.snd ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ ξ = 0 := by
            dsimp only [ξ]
            rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
              ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
            have : ((LinearMap.proj l' ∘ₗ LinearMap.snd ℚ HX (Fin (r - 1) → HZO)) ∘ₗ
                LinearMap.inr ℚ HX (Fin (r - 1) → HZO)) ∘ₗ
                LinearMap.single ℚ (fun _ : Fin (r - 1) => HZO) l = 0 := by
              apply LinearMap.ext; intro u; simp [hll]
            rw [this, LinearMap.baseChange_zero, LinearMap.zero_apply]
          dsimp only
          change (LinearMap.proj l' ∘ₗ LinearMap.snd ℚ HX (Fin (r - 1) → HZO)).baseChange ℂ ξ ∈ _
          rw [h0]
          exact Submodule.zero_mem _
    have h2' := basePullbackTotalPreserves BO Xt.over
      (eqToHom (smoothCenterBlowupVariety_over X I r hr hcodim)) pq' ⟨_, h1', rfl⟩
    have heq : (decZ l).baseChange ℂ y = toXt.baseChange ℂ (dec.baseChange ℂ ξ) := by
      dsimp only [decZ, blowupDecompositionComponents, ξ]
      rw [blowupDecompositionMapComponents_snd]
      simp only [LinearMap.baseChange_comp, LinearMap.comp_apply]
      rfl
    rw [heq]
    exact h2'
  have hdec_inj : ∀ (x : ℂ ⊗[ℚ] HX) (y : Fin (r - 1) → ℂ ⊗[ℚ] HZ),
      decX.baseChange ℂ x + ∑ j, (decZ j).baseChange ℂ (y j) = 0 →
        x = 0 ∧ ∀ j, y j = 0 := by
    intro x y hsum
    let eZO : HZ ≃ₗ[ℚ] HZO :=
      LinearEquiv.ofLinearMap toZO fromZO
        (by
          apply LinearMap.ext; intro u
          induction u using DirectSum.induction_on with
          | zero => simp
          | of k a =>
            simp only [LinearMap.comp_apply, LinearMap.id_apply]
            dsimp only [toZO, fromZO]
            rw [DirectSum.lmap_of, DirectSum.lmap_of]
            have hmap : Singular.cohomologyMap ℚ k ezTop ∘ₗ Singular.cohomologyMap ℚ k ezTopInv =
                LinearMap.id := by
              rw [← Singular.cohomologyMap_comp, hez_right, Singular.cohomologyMap_id]
            have := congrArg (fun f => f a) hmap
            simpa [LinearMap.comp_apply, LinearMap.id_apply] using
              congrArg (DirectSum.of (fun m => Singular.Cohomology ℚ (TopCat.of (ComplexPoint ZO)) m) k) this
          | add a b ha hb => simp [map_add, ha, hb])
        (LinearMap.ext fun u => htoZO_left u)
    let eXt : HBO ≃ₗ[ℚ] HXt :=
      LinearEquiv.ofLinearMap toXt fromXt
        (by
          apply LinearMap.ext; intro u
          induction u using DirectSum.induction_on with
          | zero => simp
          | of k a =>
            simp only [LinearMap.comp_apply, LinearMap.id_apply]
            dsimp only [toXt, fromXt]
            rw [DirectSum.lmap_of, DirectSum.lmap_of]
            have hmap : Singular.cohomologyMap ℚ k blTop ∘ₗ Singular.cohomologyMap ℚ k blTopInv =
                LinearMap.id := by
              rw [← Singular.cohomologyMap_comp, hbl_right, Singular.cohomologyMap_id]
            have := congrArg (fun f => f a) hmap
            simpa [LinearMap.comp_apply, LinearMap.id_apply] using
              congrArg (DirectSum.of (fun m => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Xt.over)) m) k) this
          | add a b ha hb => simp [map_add, ha, hb])
        (LinearMap.ext fun u => htoXt_left u)
    let eDec : (HX × (Fin (r - 1) → HZO)) ≃ₗ[ℚ] HBO :=
      LinearEquiv.ofBijective dec hdec_bij
    let decEquiv : (HX × (Fin (r - 1) → HZ)) ≃ₗ[ℚ] HXt :=
      ((LinearEquiv.prodCongr (LinearEquiv.refl ℚ HX)
        (LinearEquiv.piCongrRight fun _ => eZO)).trans eDec).trans eXt
    let eProd : (ℂ ⊗[ℚ] (HX × (Fin (r - 1) → HZ))) ≃ₗ[ℂ]
        (ℂ ⊗[ℚ] HX) × (Fin (r - 1) → ℂ ⊗[ℚ] HZ) :=
      (TensorProduct.prodRight ℚ ℂ ℂ HX (Fin (r - 1) → HZ)).trans
        (LinearEquiv.prodCongr (LinearEquiv.refl ℂ _)
          (TensorProduct.piRight ℚ ℂ ℂ (fun _ : Fin (r - 1) => HZ)))
    have hmap_eq : ∀ u : ℂ ⊗[ℚ] (HX × (Fin (r - 1) → HZ)),
        decEquiv.toLinearMap.baseChange ℂ u =
          decX.baseChange ℂ (eProd u).1 + ∑ j, (decZ j).baseChange ℂ ((eProd u).2 j) := by
      intro u
      induction u using TensorProduct.inductionOn with
      | tmul c p =>
        rcases p with ⟨a, f⟩
        change c ⊗ₜ[ℚ] decEquiv (a, f) =
          decX.baseChange ℂ (c ⊗ₜ[ℚ] a) + ∑ j, (decZ j).baseChange ℂ (c ⊗ₜ[ℚ] f j)
        have hdec_pt : decEquiv (a, f) = decX a + ∑ j, decZ j (f j) := by
          let F : (HX × (Fin (r - 1) → HZO)) →ₗ[ℚ] HXt := toXt.comp dec
          let g := fun j => toZO (f j)
          have hsplit : (a, g) = LinearMap.inl ℚ HX (Fin (r - 1) → HZO) a +
              ∑ j, LinearMap.inr ℚ HX (Fin (r - 1) → HZO) (Pi.single j (g j)) := by
            rw [← map_sum, Finset.univ_sum_single]
            exact Prod.ext (add_zero a).symm (zero_add g).symm
          dsimp only [decX, decZ, blowupDecompositionComponents]
          simp only [blowupDecompositionMapComponents_fst, blowupDecompositionMapComponents_snd]
          change F (a, g) = F (LinearMap.inl ℚ HX (Fin (r - 1) → HZO) a) +
            ∑ j, F (LinearMap.inr ℚ HX (Fin (r - 1) → HZO) (Pi.single j (g j)))
          rw [← map_sum, ← map_add]
          exact congrArg F hsplit
        rw [hdec_pt, TensorProduct.tmul_add, TensorProduct.tmul_sum]
        rfl
      | add a b ha hb =>
        rw [map_add, ha, hb, map_add, Prod.fst_add, map_add, Prod.snd_add]
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
        abel
    have h0 : decEquiv.toLinearMap.baseChange ℂ (eProd.symm (x, y)) = 0 := by
      rw [hmap_eq, eProd.apply_symm_apply]
      exact hsum
    have hzero : eProd.symm (x, y) = 0 :=
      (decEquiv.baseChange ℚ ℂ _ _).injective (h0.trans (map_zero (decEquiv.toLinearMap.baseChange ℂ)).symm)
    have hxy : (x, y) = (0, 0) := by
      have := congrArg eProd hzero
      simpa using this
    exact ⟨congrArg Prod.fst hxy, fun j => congrFun (congrArg Prod.snd hxy) j⟩
  have htoLin_irrel : ∀ {ι W : Type} [AddCommGroup W] [Module ℂ W] [Fintype ι]
      (d₁ d₂ : DecidableEq ι) (b : Module.Basis ι ℂ W) (N : Matrix ι ι ℂ) (v : W),
      (@Matrix.toLin ℂ _ ι ι _ _ d₁ W W _ _ _ _ b b N) v =
        (@Matrix.toLin ℂ _ ι ι _ _ d₂ W W _ _ _ _ b b N) v := by
    intro ι W _ _ _ d₁ d₂ b N v
    rw [Subsingleton.elim d₁ d₂]
  have hint_canon : ∀ (x : ℂ ⊗[ℚ] HX) (y : Fin (r - 1) → ℂ ⊗[ℚ] HZ),
      Matrix.toLin (Algebra.TensorProduct.basis ℂ φXt) (Algebra.TensorProduct.basis ℂ φXt) M
          (decX.baseChange ℂ x + ∑ j, (decZ j).baseChange ℂ (y j)) =
        decX.baseChange ℂ
          (Matrix.toLin (Algebra.TensorProduct.basis ℂ φX) (Algebra.TensorProduct.basis ℂ φX) MX x) +
          ∑ j, (decZ j).baseChange ℂ
            (Matrix.toLin (Algebra.TensorProduct.basis ℂ φZ) (Algebra.TensorProduct.basis ℂ φZ) MZ (y j)) := by
    intro x y
    have h := hint x y
    simp only [htoLin_irrel (Classical.decEq (Fin (LXt + 1))) inferInstance,
      htoLin_irrel (Classical.decEq (Fin (LX + 1))) inferInstance,
      htoLin_irrel (Classical.decEq (Fin (LZ + 1))) inferInstance] at h
    exact h
  obtain ⟨g, hg⟩ := hM
  have hfinXt : FiniteDimensional ℚ HXt := (componentwiseBettiHodgeFacts Xt.over).1
  have htoLinM : Matrix.toLin (Algebra.TensorProduct.basis ℂ φXt) (Algebra.TensorProduct.basis ℂ φXt) M =
      (hodgeGroupComplexPointActionHom HXt DXt g).toLinearMap := by
    rw [← hg]
    exact Matrix.toLin_toMatrix _ _ _
  have hfix_up : ∀ w : HXt, (1 : ℂ) ⊗ₜ[ℚ] w ∈ ⨆ p : ℤ, DXt.piece (p, p) →
      Matrix.toLin (Algebra.TensorProduct.basis ℂ φXt) (Algebra.TensorProduct.basis ℂ φXt) M
        ((1 : ℂ) ⊗ₜ[ℚ] w) = (1 : ℂ) ⊗ₜ[ℚ] w := by
    intro w hw
    have hmem_span : (1 : ℂ) ⊗ₜ[ℚ] w ∈
        Submodule.span ℂ (Set.range fun x :
          {x : HXt // (1 : ℂ) ⊗ₜ[ℚ] x ∈ ⨆ p : ℤ, DXt.piece (p, p)} => (1 : ℂ) ⊗ₜ[ℚ] (x : HXt)) :=
      Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩
    have hmem_fixed := hodgeGroupDiagonalSpan_le_fixedSubspace HXt DXt hmem_span
    have hfix := (Offline.mem_hodgeGroupComplexFixedSubspace_iff HXt DXt _).mp hmem_fixed g
    rw [htoLinM]
    exact hfix
  let j0 : Fin (r - 1) := ⟨0, by omega⟩
  have hdiagX : ∀ i ∈ SX, (1 : ℂ) ⊗ₜ[ℚ] decX (φX i) ∈ ⨆ p : ℤ, DXt.piece (p, p) := by
    intro i hi
    have htmul : decX.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] φX i) = (1 : ℂ) ⊗ₜ[ℚ] decX (φX i) := by
      rw [LinearMap.baseChange_tmul]
    rw [← htmul]
    refine Submodule.iSup_induction (fun p : ℤ => DX.piece (p, p))
      (motive := fun y => decX.baseChange ℂ y ∈ ⨆ p : ℤ, DXt.piece (p, p)) (hSX i hi)
      (fun p y hy => ?_) (by simp) (fun y₁ y₂ h₁ h₂ => ?_)
    · exact Submodule.mem_iSup_of_mem p (hdecX_hodge (p, p) y hy)
    · rw [map_add]
      exact add_mem h₁ h₂
  have hdiagZ : ∀ l ∈ SZ, (1 : ℂ) ⊗ₜ[ℚ] decZ j0 (φZ l) ∈ ⨆ p : ℤ, DXt.piece (p, p) := by
    intro l hl
    have htmul : (decZ j0).baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] φZ l) = (1 : ℂ) ⊗ₜ[ℚ] decZ j0 (φZ l) := by
      rw [LinearMap.baseChange_tmul]
    rw [← htmul]
    refine Submodule.iSup_induction (fun p : ℤ => DZ.piece (p, p))
      (motive := fun y => (decZ j0).baseChange ℂ y ∈ ⨆ p : ℤ, DXt.piece (p, p)) (hSZ l hl)
      (fun p y hy => ?_) (by simp) (fun y₁ y₂ h₁ h₂ => ?_)
    · have hmem := hdecZ_hodge j0 (p, p) y hy
      apply Submodule.mem_iSup_of_mem (p + 1)
      simpa using hmem
    · rw [map_add]
      exact add_mem h₁ h₂
  constructor
  · intro i hi k
    have hfixX : Matrix.toLin (Algebra.TensorProduct.basis ℂ φX) (Algebra.TensorProduct.basis ℂ φX) MX
        ((1 : ℂ) ⊗ₜ[ℚ] φX i) = (1 : ℂ) ⊗ₜ[ℚ] φX i := by
      have hA := hint_canon ((1 : ℂ) ⊗ₜ[ℚ] φX i) 0
      simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero] at hA
      have htmul : decX.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] φX i) = (1 : ℂ) ⊗ₜ[ℚ] decX (φX i) := by
        rw [LinearMap.baseChange_tmul]
      rw [htmul, hfix_up (decX (φX i)) (hdiagX i hi), ← htmul] at hA
      have hdiff : decX.baseChange ℂ
          (Matrix.toLin (Algebra.TensorProduct.basis ℂ φX) (Algebra.TensorProduct.basis ℂ φX) MX
            ((1 : ℂ) ⊗ₜ[ℚ] φX i) - (1 : ℂ) ⊗ₜ[ℚ] φX i) +
          ∑ j, (decZ j).baseChange ℂ (0 : ℂ ⊗[ℚ] HZ) = 0 := by
        simp only [map_sub, map_zero, Finset.sum_const_zero, add_zero]
        exact sub_eq_zero.mpr hA.symm
      exact sub_eq_zero.mp (hdec_inj _ _ hdiff).1
    have hcoord : MX k i = (Algebra.TensorProduct.basis ℂ φX).repr ((1 : ℂ) ⊗ₜ[ℚ] φX i) k := by
      have h1 : MX k i = (LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φX)
          (Algebra.TensorProduct.basis ℂ φX)
          (Matrix.toLin (Algebra.TensorProduct.basis ℂ φX) (Algebra.TensorProduct.basis ℂ φX) MX)) k i := by
        rw [LinearMap.toMatrix_toLin]
      rw [h1, LinearMap.toMatrix_apply, Algebra.TensorProduct.basis_apply, hfixX]
    rw [hcoord, ← Algebra.TensorProduct.basis_apply φX i, Module.Basis.repr_self,
      Finsupp.single_apply]
    by_cases h : i = k
    · simp [h]
    · simp [h, Ne.symm h]
  · intro l hl k
    have hfixZ : Matrix.toLin (Algebra.TensorProduct.basis ℂ φZ) (Algebra.TensorProduct.basis ℂ φZ) MZ
        ((1 : ℂ) ⊗ₜ[ℚ] φZ l) = (1 : ℂ) ⊗ₜ[ℚ] φZ l := by
      let yVec : Fin (r - 1) → ℂ ⊗[ℚ] HZ := Pi.single j0 ((1 : ℂ) ⊗ₜ[ℚ] φZ l)
      have hA := hint_canon 0 yVec
      simp only [map_zero, zero_add] at hA
      have hL : ∑ j, (decZ j).baseChange ℂ (yVec j) =
          (decZ j0).baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] φZ l) := by
        rw [Finset.sum_eq_single j0]
        · simp [yVec]
        · intro j _ hj; simp [yVec, hj]
        · simp
      have hR : ∑ j, (decZ j).baseChange ℂ
          (Matrix.toLin (Algebra.TensorProduct.basis ℂ φZ) (Algebra.TensorProduct.basis ℂ φZ) MZ (yVec j)) =
          (decZ j0).baseChange ℂ
            (Matrix.toLin (Algebra.TensorProduct.basis ℂ φZ) (Algebra.TensorProduct.basis ℂ φZ) MZ
              ((1 : ℂ) ⊗ₜ[ℚ] φZ l)) := by
        rw [Finset.sum_eq_single j0]
        · simp [yVec]
        · intro j _ hj; simp [yVec, hj]
        · simp
      rw [hL, hR] at hA
      have htmul : (decZ j0).baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] φZ l) =
          (1 : ℂ) ⊗ₜ[ℚ] decZ j0 (φZ l) := by
        rw [LinearMap.baseChange_tmul]
      rw [htmul, hfix_up (decZ j0 (φZ l)) (hdiagZ l hl), ← htmul] at hA
      let dVec : Fin (r - 1) → ℂ ⊗[ℚ] HZ :=
        Pi.single j0
          (Matrix.toLin (Algebra.TensorProduct.basis ℂ φZ) (Algebra.TensorProduct.basis ℂ φZ) MZ
            ((1 : ℂ) ⊗ₜ[ℚ] φZ l) - (1 : ℂ) ⊗ₜ[ℚ] φZ l)
      have hdiff : decX.baseChange ℂ (0 : ℂ ⊗[ℚ] HX) +
          ∑ j : Fin (r - 1), (decZ j).baseChange ℂ (dVec j) = 0 := by
        rw [map_zero, zero_add, Finset.sum_eq_single j0]
        · simp only [dVec, Pi.single_eq_same, map_sub]
          exact sub_eq_zero.mpr hA.symm
        · intro j _ hj; simp [dVec, hj]
        · simp
      have hj0 := (hdec_inj _ _ hdiff).2 j0
      simp only [dVec, Pi.single_eq_same] at hj0
      exact sub_eq_zero.mp hj0
    have hcoord : MZ k l = (Algebra.TensorProduct.basis ℂ φZ).repr ((1 : ℂ) ⊗ₜ[ℚ] φZ l) k := by
      have h1 : MZ k l = (LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φZ)
          (Algebra.TensorProduct.basis ℂ φZ)
          (Matrix.toLin (Algebra.TensorProduct.basis ℂ φZ) (Algebra.TensorProduct.basis ℂ φZ) MZ)) k l := by
        rw [LinearMap.toMatrix_toLin]
      rw [h1, LinearMap.toMatrix_apply, Algebra.TensorProduct.basis_apply, hfixZ]
    rw [hcoord, ← Algebra.TensorProduct.basis_apply φZ l, Module.Basis.repr_self,
      Finsupp.single_apply]
    by_cases h : l = k
    · simp [h]
    · simp [h, Ne.symm h]

end HodgeAtoms
