module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.blowupDecompositionComponents.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.IsDecompositionIntertwining
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.components.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData

public noncomputable section

open AlgebraicGeometry AlgebraicTopology Singular CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

/-- The components of `dec` from `HodgeAtoms.blowupHodgeAction` are the components of
`HodgeAtoms.blowupDecompositionComponents` (transporting the center copy through `eZ`), so the
block action of the Hodge group on the blowup cohomology intertwines `dec` in the bases `φ_X`,
`φ_Z`, `φ_X̃`. -/
theorem isDecompositionIntertwining_of_blowupHodgeAction
    (X Z : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (n : ℕ) (hn : SmoothOfRelativeDimension n X.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)) (hrn : r ≤ n)
    {JXt JX JZ : Type} [Fintype JXt] [DecidableEq JXt]
    [Fintype JX] [DecidableEq JX] [Fintype JZ] [DecidableEq JZ]
    (φXt : Module.Basis JXt ℚ (DirectSum ℕ (fun k =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint
        (smoothCenterBlowupVariety X I r hr hcodim).over)) k)))
    (φX : Module.Basis JX ℚ (DirectSum ℕ (fun k =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) k)))
    (φZ : Module.Basis JZ ℚ (DirectSum ℕ (fun k =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) k))) :
    let Xt := smoothCenterBlowupVariety X I r hr hcodim
    let VXt := ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Xt.over)) k : Type)
    let HXt := smoothProjectiveBettiHodgeStructure Xt.over
    letI : FiniteDimensional ℚ VXt := (componentwiseBettiHodgeFacts Xt.over).1
    let GB := Subobject.underlying.obj (Offline.hodgeGroup VXt HXt).1
    ∀ pt : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj GB,
      ∃ (MX : Matrix JX JX ℂ) (MZ : Matrix JZ JZ ℂ),
        IsDecompositionIntertwining φXt φX φZ
          (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).1
          (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).2
          (LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φXt)
            (Algebra.TensorProduct.basis ℂ φXt)
            (hodgeGroupComplexPointActionHom VXt HXt pt).toLinearMap)
          MX MZ := by
  dsimp only
  intro pt
  classical
  let Xt := smoothCenterBlowupVariety X I r hr hcodim
  let YB : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.blowUpπ ≫ X.over.hom)
  let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ X.over.hom)
  let cn := masterCenterNormalData X I r hr hcodim
  letI : IsProjective X.over.hom := X.projective
  letI : SmoothOfRelativeDimension n YB.hom :=
    smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
  letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
  letI : IsProjective YB.hom :=
    cn.2.2.2.2.2.2.2.2.2.2.2.1
  letI : Smooth YZ.hom :=
    SmoothOfRelativeDimension.smooth (n := n - r) (f := I.subschemeι ≫ X.over.hom)
  letI : IsProjective YZ.hom := closedSubscheme_isProjective ℂ X.over.hom I.subschemeι
  let HB := smoothProjectiveBettiHodgeStructure YB
  let VB : Type := ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint YB)) k : Type)
  letI : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
  let HX := smoothProjectiveBettiHodgeStructure X.over
  let VX : Type := ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X.over)) k : Type)
  letI : FiniteDimensional ℚ VX := (componentwiseBettiHodgeFacts X.over).1
  let HZ := smoothProjectiveBettiHodgeStructure YZ
  let VZ : Type := ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint YZ)) k : Type)
  letI : FiniteDimensional ℚ VZ := (componentwiseBettiHodgeFacts YZ).1
  let HZrat : Type := ⨁ k : ℕ,
    (Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) k : Type)
  let gB := hodgeGroupComplexPointActionHom VB HB pt
  have hBHA := blowupHodgeAction X.over.hom n r I hr hrn
  obtain ⟨χX, χZ, -, -, hpresAll⟩ := hBHA.2.2
  let gX := hodgeGroupComplexPointActionHom VX HX
    (pt ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map χX)
  let gZ := hodgeGroupComplexPointActionHom VZ HZ
    (pt ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map χZ)
  -- The transport between the cohomology of `Z` and of the center as a subscheme of `X`.
  let ezIso : TopCat.of (ComplexPoint YZ) ≅ TopCat.of (ComplexPoint Z.over) :=
    TopCat.isoOfHomeo (Point.isoMapHomeomorph eZ).symm
  let ezTop : TopCat.of (ComplexPoint YZ) ⟶ TopCat.of (ComplexPoint Z.over) :=
    TopCat.ofHom (Point.continuousMap eZ.inv)
  let ezTopInv : TopCat.of (ComplexPoint Z.over) ⟶ TopCat.of (ComplexPoint YZ) :=
    TopCat.ofHom (Point.continuousMap eZ.hom)
  have hezHom : ezIso.hom = ezTop := by
    dsimp only [ezIso, ezTop]
    rw [TopCat.isoOfHomeo_hom]
    apply TopCat.ext
    intro z
    rfl
  have hezInv : ezIso.inv = ezTopInv := by
    dsimp only [ezIso, ezTopInv]
    rw [TopCat.isoOfHomeo_inv]
    apply TopCat.ext
    intro z
    rfl
  have hez1 : ezTop ≫ ezTopInv = 𝟙 (TopCat.of (ComplexPoint YZ)) := by
    rw [← hezHom, ← hezInv]
    exact ezIso.hom_inv_id
  have hez2 : ezTopInv ≫ ezTop = 𝟙 (TopCat.of (ComplexPoint Z.over)) := by
    rw [← hezHom, ← hezInv]
    exact ezIso.inv_hom_id
  let toZO : HZrat →ₗ[ℚ] VZ :=
    DirectSum.lmap fun k => Singular.cohomologyMap ℚ k ezTop
  let toZOinv : VZ →ₗ[ℚ] HZrat :=
    DirectSum.lmap fun k => Singular.cohomologyMap ℚ k ezTopInv
  have htoZO_left : toZOinv ∘ₗ toZO = LinearMap.id := by
    dsimp only [toZO, toZOinv]
    rw [← DirectSum.lmap_comp]
    have h : (fun k : ℕ => (Singular.cohomologyMap ℚ k ezTopInv) ∘ₗ
        (Singular.cohomologyMap ℚ k ezTop)) = fun _ => LinearMap.id := by
      funext k
      rw [← Singular.cohomologyMap_comp ℚ k ezTopInv ezTop, hez2,
        Singular.cohomologyMap_id]
    rw [h, DirectSum.lmap_id]
  have htoZO_right : toZO ∘ₗ toZOinv = LinearMap.id := by
    dsimp only [toZO, toZOinv]
    rw [← DirectSum.lmap_comp]
    have h : (fun k : ℕ => (Singular.cohomologyMap ℚ k ezTop) ∘ₗ
        (Singular.cohomologyMap ℚ k ezTopInv)) = fun _ => LinearMap.id := by
      funext k
      rw [← Singular.cohomologyMap_comp ℚ k ezTop ezTopInv, hez1,
        Singular.cohomologyMap_id]
    rw [h, DirectSum.lmap_id]
  let toZOEquiv : HZrat ≃ₗ[ℚ] VZ :=
    LinearEquiv.ofLinearMap toZO toZOinv htoZO_right htoZO_left
  let toZOC : (ℂ ⊗[ℚ] HZrat) ≃ₗ[ℂ] (ℂ ⊗[ℚ] VZ) :=
    toZOEquiv.baseChange ℚ ℂ HZrat VZ
  have htoZOC_apply : ∀ y : ℂ ⊗[ℚ] HZrat,
      toZOC.toLinearMap y = toZO.baseChange ℂ y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul c v =>
        change (toZOEquiv.baseChange ℚ ℂ HZrat VZ) (c ⊗ₜ[ℚ] v) =
          toZO.baseChange ℂ (c ⊗ₜ[ℚ] v)
        rw [LinearEquiv.baseChange_tmul, LinearMap.baseChange_tmul]
        rfl
    | add x y hx hy => simp [map_add, hx, hy]
  let gZ_Z : (ℂ ⊗[ℚ] HZrat) ≃ₗ[ℂ] (ℂ ⊗[ℚ] HZrat) :=
    (toZOC.trans gZ).trans toZOC.symm
  have hgZ_Z : ∀ w : ℂ ⊗[ℚ] HZrat,
      toZO.baseChange ℂ (gZ_Z.toLinearMap w) =
        gZ.toLinearMap (toZO.baseChange ℂ w) := by
    intro w
    rw [← htoZOC_apply w, ← htoZOC_apply (gZ_Z.toLinearMap w)]
    change toZOC.toLinearMap (gZ_Z.toLinearMap w) =
      gZ.toLinearMap (toZOC.toLinearMap w)
    dsimp only [gZ_Z]
    change toZOC (toZOC.symm (gZ (toZOC w))) = gZ (toZOC w)
    exact toZOC.apply_symm_apply _
  let MX : Matrix JX JX ℂ :=
    LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φX)
      (Algebra.TensorProduct.basis ℂ φX) gX.toLinearMap
  let MZ : Matrix JZ JZ ℂ :=
    LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φZ)
      (Algebra.TensorProduct.basis ℂ φZ) gZ_Z.toLinearMap
  -- Identify `blowupDecompositionComponents` with the restricted decomposition map.
  have htoXt : (DirectSum.lmap (fun k : ℕ =>
      Singular.cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap
        (eqToHom (smoothCenterBlowupVariety_over X I r hr hcodim))))) :
      (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint
        (Over.mk (I.blowUpπ ≫ X.over.hom)))) k : Type)) →ₗ[ℚ]
      (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Xt.over)) k : Type))) =
      LinearMap.id := by
    have hEq : eqToHom (smoothCenterBlowupVariety_over X I r hr hcodim) =
        𝟙 Xt.over :=
      CategoryTheory.eqToHom_refl Xt.over (smoothCenterBlowupVariety_over X I r hr hcodim)
    have hbl : TopCat.ofHom (Point.continuousMap
        (eqToHom (smoothCenterBlowupVariety_over X I r hr hcodim))) =
        𝟙 (TopCat.of (ComplexPoint Xt.over)) := by
      rw [hEq]
      apply TopCat.ext
      intro z
      rfl
    have hfun : (fun k : ℕ => Singular.cohomologyMap ℚ k
        (TopCat.ofHom (Point.continuousMap
          (eqToHom (smoothCenterBlowupVariety_over X I r hr hcodim))))) =
        fun _ => LinearMap.id := by
      funext k
      exact (congrArg (fun f => Singular.cohomologyMap ℚ k f) hbl).trans
        (AlgebraicTopology.Singular.cohomologyMap_id ℚ
          (TopCat.of (ComplexPoint Xt.over)) k)
    exact (congrArg DirectSum.lmap hfun).trans DirectSum.lmap_id
  let dec := blowupDecompositionMap X.over.hom n r I hr hrn
  let decX : (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X.over)) k : Type)) →ₗ[ℚ] VB :=
    dec ∘ₗ LinearMap.inl ℚ _ _
  let decZ : Fin (r - 1) → VZ →ₗ[ℚ] VB := fun l =>
    dec ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l
  have hd1 : (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).1 =
      decX := by
    rw [blowupDecompositionComponents_eq_def]
    dsimp only
    rw [blowupDecompositionMapComponents_fst, htoXt]
    rfl
  have hd2 : ∀ l : Fin (r - 1),
      (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).2 l =
        decZ l ∘ₗ toZO := by
    intro l
    rw [blowupDecompositionComponents_eq_def]
    dsimp only
    rw [blowupDecompositionMapComponents_snd, htoXt]
    rfl
  -- Transport the two intertwining identities of `blowupHodgeAction`.
  have hXint := (hpresAll pt).1
  have hZint := (hpresAll pt).2.1
  have h₁ : ∀ x : ℂ ⊗[ℚ] VX,
      gB.toLinearMap ((blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).1.baseChange ℂ x) =
        (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).1.baseChange ℂ
          (gX.toLinearMap x) := by
    intro x
    rw [hd1]
    have h := LinearMap.congr_fun hXint x
    exact h
  have h₂ : ∀ (l : Fin (r - 1)) (z : ℂ ⊗[ℚ] HZrat),
      gB.toLinearMap (((blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).2 l).baseChange ℂ z) =
        ((blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).2 l).baseChange ℂ
          (gZ_Z.toLinearMap z) := by
    intro l z
    rw [hd2 l]
    have hcomp : LinearMap.baseChange ℂ (decZ l ∘ₗ toZO) =
        LinearMap.baseChange ℂ (decZ l) ∘ₗ LinearMap.baseChange ℂ toZO :=
      LinearMap.baseChange_comp (A := ℂ) (f := toZO) (g := decZ l)
    have hz : ∀ w, (LinearMap.baseChange ℂ (decZ l ∘ₗ toZO)) w =
        (LinearMap.baseChange ℂ (decZ l)) ((LinearMap.baseChange ℂ toZO) w) :=
      fun w => congrArg (fun f => f w) hcomp
    have hZ := LinearMap.congr_fun (hZint l) ((LinearMap.baseChange ℂ toZO) z)
    calc
      gB.toLinearMap ((LinearMap.baseChange ℂ (decZ l ∘ₗ toZO)) z)
          = gB.toLinearMap ((LinearMap.baseChange ℂ (decZ l))
              ((LinearMap.baseChange ℂ toZO) z)) :=
            congrArg (fun u => gB.toLinearMap u) (hz z)
      _ = (LinearMap.baseChange ℂ (decZ l))
            ((LinearMap.baseChange ℂ toZO) (gZ_Z.toLinearMap z)) :=
          hZ.trans (congrArg (fun u => (LinearMap.baseChange ℂ (decZ l)) u)
            (hgZ_Z z).symm)
      _ = (LinearMap.baseChange ℂ (decZ l ∘ₗ toZO)) (gZ_Z.toLinearMap z) :=
          (hz (gZ_Z.toLinearMap z)).symm
  refine ⟨MX, MZ, ?_⟩
  intro x y
  change Matrix.toLin (Algebra.TensorProduct.basis ℂ φXt)
      (Algebra.TensorProduct.basis ℂ φXt)
      (LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φXt)
        (Algebra.TensorProduct.basis ℂ φXt) gB.toLinearMap)
      ((blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).1.baseChange ℂ x +
        ∑ j, ((blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).2 j).baseChange ℂ
          (y j)) =
    (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).1.baseChange ℂ
        (Matrix.toLin (Algebra.TensorProduct.basis ℂ φX)
          (Algebra.TensorProduct.basis ℂ φX) MX x) +
      ∑ j, ((blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).2 j).baseChange ℂ
          (Matrix.toLin (Algebra.TensorProduct.basis ℂ φZ)
            (Algebra.TensorProduct.basis ℂ φZ) MZ (y j))
  dsimp only [MX, MZ]
  have hlinXt : Matrix.toLin (Algebra.TensorProduct.basis ℂ φXt)
      (Algebra.TensorProduct.basis ℂ φXt)
      (LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φXt)
        (Algebra.TensorProduct.basis ℂ φXt) gB.toLinearMap) = gB.toLinearMap :=
    Matrix.toLin_toMatrix _ _ gB.toLinearMap
  have hlinX : Matrix.toLin (Algebra.TensorProduct.basis ℂ φX)
      (Algebra.TensorProduct.basis ℂ φX)
      (LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φX)
        (Algebra.TensorProduct.basis ℂ φX) gX.toLinearMap) = gX.toLinearMap :=
    Matrix.toLin_toMatrix _ _ gX.toLinearMap
  have hlinZ : Matrix.toLin (Algebra.TensorProduct.basis ℂ φZ)
      (Algebra.TensorProduct.basis ℂ φZ)
      (LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φZ)
        (Algebra.TensorProduct.basis ℂ φZ) gZ_Z.toLinearMap) = gZ_Z.toLinearMap :=
    Matrix.toLin_toMatrix _ _ gZ_Z.toLinearMap
  rw [hlinXt, hlinX, hlinZ]
  have hsplit : gB.toLinearMap
        ((blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).1.baseChange ℂ x +
          ∑ j, ((blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).2 j).baseChange ℂ
            (y j)) =
      gB.toLinearMap ((blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).1.baseChange ℂ x) +
        gB.toLinearMap (∑ j,
          ((blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).2 j).baseChange ℂ
            (y j)) :=
    LinearMap.map_add gB.toLinearMap _ _
  have hsum : gB.toLinearMap (∑ j,
        ((blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).2 j).baseChange ℂ
          (y j)) =
      ∑ j, gB.toLinearMap
        (((blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).2 j).baseChange ℂ
          (y j)) :=
    map_sum gB.toLinearMap (fun j =>
      ((blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).2 j).baseChange ℂ
        (y j)) Finset.univ
  have hterm : ∑ j, gB.toLinearMap
        (((blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).2 j).baseChange ℂ
          (y j)) =
      ∑ j, ((blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).2 j).baseChange ℂ
          (gZ_Z.toLinearMap (y j)) :=
    Finset.sum_congr rfl fun j _ => h₂ j (y j)
  refine hsplit.trans ?_
  refine (congrArg (fun u => gB.toLinearMap
      ((blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).1.baseChange ℂ x) + u)
      hsum).trans ?_
  exact congrArg₂ (fun a b => a + b) (h₁ x) hterm

end HodgeAtoms
