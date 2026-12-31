module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.base_kirwan_images.exceptional_basis_disjoint
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant

public section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- The base Kirwan map `κ_X` vanishes on every exceptional slice basis class
`c_{l,m} = ĵ_*(p̂^l π̂* φ_{Z,m})` for `0 ≤ l ≤ r - 2`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.base_kirwan_images.exceptional_basis"]
theorem baseKirwanImageExceptionalBasis
    (X : Over S) (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData)
    [ConnectedSpace I.subscheme] [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X,I]))) :
    let c := actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ
    ∀ (q : ℕ) (l : Fin (r - 1)) (m : ιZ q),
      (kirwanMapX g (2 * l.val + q + 2)).hom (c.2.1 q l m) = 0 := by
  intro c q l m
  change (kirwanMapX g (2 * l.val + q + 2)).hom
    ((actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ).2.1 q l m) = 0
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (masterBlowup X I)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul (masterBlowup X I)
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  have hfix : ∀ (t : ℂˣ) (x : ComplexPoint X),
      Point.continuousMap g.infinityComponent (t • x) =
        t • Point.continuousMap g.infinityComponent x :=
    masterFixedInclusion_equivariant g (Limits.coprod.inl ≫ Limits.coprod.inl)
      (iF := g.infinityComponent) (by simp)
  have hT2W : ∀ s, T2Space (borelApproximation (ComplexPoint (masterBlowup X I)) s) := by
    intro s
    exact ((degenerationBorelStageGeometryData X hX I r hr hcodim g h).2.2.2 s).2.2.1
  have hCompactX : ∀ s, CompactSpace (borelApproximation (ComplexPoint X) s) := by
    intro s
    letI : IsProjective X.hom := hX.2
    letI : MulAction ℂˣ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) :=
      SubMulAction.mulAction _
    letI : MulAction ℂˣ
        ((Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × ComplexPoint X) := Prod.mulAction
    change CompactSpace (_root_.Quotient (MulAction.orbitRel ℂˣ
      ((Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × ComplexPoint X)))
    let Sph := Metric.sphere (0 : Fin (s + 1) → ℂ) 1
    let inclSph : Sph × ComplexPoint X → (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × ComplexPoint X :=
      fun p =>
        (⟨p.1.1, by
          intro hp
          have hs : (0 : Fin (s + 1) → ℂ) ∈ Sph := by
            simpa [hp] using p.1.property
          have h01 : (0 : ℝ) = 1 := by simpa [Sph, dist_self] using hs
          exact zero_ne_one h01⟩, p.2)
    have hinclSph : Continuous inclSph := by
      have hfst : Continuous fun p : Sph × ComplexPoint X =>
          (⟨p.1.1, by
            intro hp
            have hs : (0 : Fin (s + 1) → ℂ) ∈ Sph := by
              simpa [hp] using p.1.property
            have h01 : (0 : ℝ) = 1 := by simpa [Sph, dist_self] using hs
            exact zero_ne_one h01⟩ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) := by
        refine (Topology.IsInducing.subtypeVal.continuous_iff).2 ?_
        have hval : Continuous fun p : Sph × ComplexPoint X => (p.1.1 : Fin (s + 1) → ℂ) :=
          continuous_subtype_val.comp continuous_fst
        exact hval
      exact hfst.prodMk continuous_snd
    let K : Set ((Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × ComplexPoint X) := inclSph '' Set.univ
    have hK : IsCompact K := by
      have : CompactSpace Sph := by infer_instance
      letI : CompactSpace Sph := this
      change IsCompact (inclSph '' Set.univ)
      exact isCompact_univ.image hinclSph
    have hKG : ∀ x : (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × ComplexPoint X,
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
  have hclosed : ∀ s, IsClosed
      (Set.range (borelApproximationMap (Point.continuousMap g.infinityComponent) hfix s)) := by
    intro s
    letI := hT2W s
    letI := hCompactX s
    have hcomp : IsCompact (Set.range
        (borelApproximationMap (Point.continuousMap g.infinityComponent) hfix s)) := by
      rw [← Set.image_univ]
      exact isCompact_univ.image
        (borelApproximationMap (Point.continuousMap g.infinityComponent) hfix s).hom.continuous
    exact hcomp.isClosed
  have h0 := actualSliceFamily_snd_pullback_eq_zero_of_disjoint X hX I r hr hcodim g h bX bZ
    hUnitX hUnitZ (Point.continuousMap g.infinityComponent) (exceptionalBasisDisjoint X I g)
    hfix hclosed q l m
  have hkir := kirwanMapX_hom_apply g (2 * l.val + q + 2)
    ((actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ).2.1 q l m) hfix
  have hcomp := TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ)
    (TopCat.ofHom
      { toFun := fun x => TauCeti.BalancedProduct.mk ℂˣ
          (E := ((Units.nonZeroSubMul ℂ (Fin (2 * l.val + q + 2 + 1) → ℂ))))
          ⟨Pi.single 0 1, by
            change Pi.single 0 1 ≠ (0 : Fin (2 * l.val + q + 2 + 1) → ℂ); simp⟩ x
        continuous_toFun := continuous_quotient_mk'.comp
          (continuous_const.prodMk continuous_id) } :
      TopCat.of (ComplexPoint X) ⟶ borelApproximation (ComplexPoint X) (2 * l.val + q + 2))
    (borelApproximationMap (Point.continuousMap g.infinityComponent) hfix (2 * l.val + q + 2))
    (2 * l.val + q + 2)
  rw [hkir, hcomp, ModuleCat.hom_comp]
  exact (congrArg (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) _ _).hom h0).trans (map_zero _)

end HodgeAtoms
