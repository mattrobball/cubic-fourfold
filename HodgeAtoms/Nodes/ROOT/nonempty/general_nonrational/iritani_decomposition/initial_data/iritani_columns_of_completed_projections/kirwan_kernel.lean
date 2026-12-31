module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX
public import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_kernel
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterNormalChernClasses_exists_unique

public noncomputable section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj TensorProduct Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- Any equivariant class on `W` whose Borel restrictions to both `X` and `Z` vanish is killed by
`masterKirwanMapTotal`, assuming a normalized `eZ` (`X ↦ borelLambda`, `C a ↦ ordinaryToBorel`)
and the ambient and exceptional slice-column identities for `actualSliceFamily`. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.0.HodgeAtoms.iritaniColumns_kirwan_kernel_of_restrictions_zero"]
theorem iritaniColumns_kirwan_kernel_of_restrictions_zero
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = (TopCat.of (ComplexPoint X.over)).singularCohomologyZeroOne (k := ℂ))
    (hUnitZ : ∃ i, bZ 0 i = (TopCat.of (ComplexPoint Z[X.over,I])).singularCohomologyZeroOne (k := ℂ)) :
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : ConnectedSpace X.over.left := inferInstance
    letI : Smooth X.over.hom := X.smooth
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
    let hUnitX' := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)
    let hUnitZ' := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)
    let c := actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension g h bX bZ hUnitX' hUnitZ'
    let H := BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ
    let cX (i : Σ d, ιX d) : H := DirectSum.of _ i.1 (c.1 i.1 i.2)
    let cZ (i : Σ d, Fin (r - 1) × ιZ d) : H :=
      DirectSum.of _ (2 * i.2.1.val + i.1 + 2) (c.2.1 i.1 i.2.1 i.2.2)
    let φX (i : Σ d, ιX d) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
    let φZ (i : Σ d, ιZ d) : HZ := DirectSum.of _ i.1 (bZ i.1 i.2)
    let inclZ : Z[X.over,I] ⟶ X.over := Over.homMk I.subschemeι rfl
    let restrictZ : HX →ₐ[ℂ] HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap inclZ)
    let κX : H →ₗ[ℂ] HX := DirectSum.toModule ℂ ℕ _ fun d =>
      (DirectSum.lof ℂ ℕ _ d).comp (kirwanMapX g d).hom
    ∀ (eZ : Polynomial HZ ≃+* BorelCohomologyRing (ComplexPoint Z[X.over,I]) ℂ),
      eZ Polynomial.X = borelLambda (ComplexPoint Z[X.over,I]) ℂ →
      (∀ a, eZ (Polynomial.C a) = ordinaryToBorelCohomology (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) a) →
      (∀ i : Σ d, ιX d, κX (cX i) = φX i ∧
        (masterBorelRestriction (R := ℂ) X.over I g (cX i)).2.1 = eZ (Polynomial.C (restrictZ (φX i)))) →
      (∀ i : Σ d, Fin (r - 1) × ιZ d, κX (cZ i) = 0 ∧
        (masterBorelRestriction (R := ℂ) X.over I g (cZ i)).2.1 =
          eZ (((-1 : ℂ) ^ i.2.1.val) •
            (Polynomial.C (φZ ⟨i.1, i.2.2⟩) * Polynomial.X ^ (i.2.1.val + 1)))) →
      ∀ u : H,
        (masterBorelRestriction (R := ℂ) X.over I g u).1 = 0 →
        (masterBorelRestriction (R := ℂ) X.over I g u).2.1 = 0 →
        masterKirwanMapTotal X.over I g h u = 0 := by
  classical
  dsimp only
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  haveI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  haveI : ConnectedSpace X.over.left := inferInstance
  haveI : ConnectedSpace I.subscheme := inferInstance
  haveI : Smooth X.over.hom := X.smooth
  haveI : IsProjective X.over.hom := X.projective
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  intro eZ heZX heZC hAmb hExc u huX huZ
  let hUnitX' := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)
  let hUnitZ' := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _)
  let c := actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension g h bX bZ hUnitX' hUnitZ'
  let H := BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ
  let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
  let HZ := OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ
  let HT := OrdinaryCohomologyRing (ComplexPoint Bl[X.over,I]) ℂ
  let cX (i : Σ d, ιX d) : H := DirectSum.of _ i.1 (c.1 i.1 i.2)
  let cZ (i : Σ d, Fin (r - 1) × ιZ d) : H :=
    DirectSum.of _ (2 * i.2.1.val + i.1 + 2) (c.2.1 i.1 i.2.1 i.2.2)
  let φX (i : Σ d, ιX d) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
  let φZ (i : Σ d, ιZ d) : HZ := DirectSum.of _ i.1 (bZ i.1 i.2)
  let κT : H →ₗ[ℂ] HT := masterKirwanMapTotal X.over I g h
  let κX : H →ₗ[ℂ] HX := DirectSum.toModule ℂ ℕ _ fun d =>
    (DirectSum.lof ℂ ℕ _ d).comp (kirwanMapX g d).hom
  let ρ := masterBorelRestriction (R := ℂ) X.over I g
  -- Expand `κT u` in `blowup_cohomology_basis`.
  obtain ⟨_, hBX_k, hBZ_k, bT, hbT⟩ :=
    blowup_cohomology_basis X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension g h bX bZ hUnitX' hUnitZ'
  let Index := (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)
  let coeffs : Index →₀ ℂ := bT.repr (κT u)
  let v₀ : H := coeffs.sum fun α a => a • Sum.elim cX cZ α
  have hv₀_κT : κT v₀ = κT u := by
    dsimp only [v₀]
    rw [map_finsuppSum]
    have hterm : ∀ (α : Index) (a : ℂ), κT (a • Sum.elim cX cZ α) = a • bT α := by
      intro α a
      rw [map_smul, hbT α]
      cases α with
      | inl i =>
        dsimp only [Sum.elim_inl, cX, κT]
        rw [masterKirwanMapTotal_apply_of X.over I g h i.1 (c.1 i.1 i.2), hBX_k i.1 i.2]
        rfl
      | inr i =>
        dsimp only [Sum.elim_inr, cZ, κT]
        rw [masterKirwanMapTotal_apply_of X.over I g h (2 * i.2.1.val + i.1 + 2) (c.2.1 i.1 i.2.1 i.2.2),
          hBZ_k i.1 i.2.1 i.2.2]
        rfl
    simp_rw [hterm]
    exact bT.linearCombination_repr (κT u)
  -- Helper: `eZ.symm` is `ℂ`-linear.
  have heZ_smul : ∀ (a : ℂ) (p : Polynomial HZ), eZ (a • p) = a • eZ p := by
    intro a p
    have h1 : a • p = Polynomial.C (algebraMap ℂ HZ a) * p := by
      ext n
      rw [Polynomial.coeff_C_mul, ← Algebra.smul_def]
      rfl
    rw [h1, map_mul, heZC, AlgHom.commutes, ← Algebra.smul_def]
  have heZ_symm_smul : ∀ (a : ℂ) (x : BorelCohomologyRing (ComplexPoint Z[X.over,I]) ℂ),
      eZ.symm (a • x) = a • eZ.symm x := by
    intro a x
    apply eZ.injective
    rw [eZ.apply_symm_apply, heZ_smul, eZ.apply_symm_apply]
  have hρZ_smul : ∀ (a : ℂ) (x : H), (ρ (a • x)).2.1 = a • (ρ x).2.1 := by
    intro a x
    rw [map_smul]
    rfl
  have hcoeff_sum : ∀ {α : Type} (s : Finset α) (f : α → Polynomial HZ) (n : ℕ),
      (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
    intro α s f n
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  -- Apply `masterBorelKirwanKernel` to `u - v₀`.
  have hdiff0 : κT (u - v₀) = 0 := by rw [map_sub, hv₀_κT, sub_self]
  obtain ⟨qG, aG, cG, hker⟩ := (masterBorelKirwanKernel X.over I r hr codimension g h (u - v₀)).mp hdiff0
  have hSupp := masterBorelSupportRestrictions X.over I r hr codimension g
  have hGysin0 := masterBorelSupportGysin_fst_restriction_eq_zero X.over I r hr codimension g qG
  -- Restrict `u - v₀ = push.1 qG + push.2.1 aG + push.2.2 cG` to `Z`.
  let ch := (masterNormalChernClasses_exists_unique X.over I r hr codimension g).exists.choose
  have hch0 : ch 0 = 1 :=
    (masterNormalChernClasses_exists_unique X.over I r hr codimension g).exists.choose_spec.1
  let e := ∑ a : Fin (r + 1),
    ordinaryToBorelCohomology (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) (ch a) *
      (-borelLambda (ComplexPoint Z[X.over,I]) ℂ) ^ (r - a.val)
  have hresZ : -(ρ v₀).2.1 = e * cG := by
    have h1 := congrArg (fun x => (ρ x).2.1) hker
    dsimp only [ρ] at h1 ⊢
    simp only [map_sub, map_add, Prod.snd_sub, Prod.fst_sub, Prod.snd_add, Prod.fst_add, huZ,
      zero_sub, hGysin0.2, hSupp.2.2.2.1 aG, hSupp.2.2.2.2.1 cG, zero_add] at h1
    exact h1
  -- Compute `eZ.symm (ρ v₀).2.1` explicitly.
  have hρZ_v0 : eZ.symm (ρ v₀).2.1 =
      coeffs.sum fun α a => a • Sum.elim
        (fun i => Polynomial.C (ordinaryCohomologyPullback ℂ (Point.continuousMap (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over)) (φX i)))
        (fun i => ((-1 : ℂ) ^ i.2.1.val) • (Polynomial.C (φZ ⟨i.1, i.2.2⟩) * Polynomial.X ^ (i.2.1.val + 1))) α := by
    dsimp only [v₀]
    rw [Finsupp.sum, map_sum, Prod.snd_sum, Prod.fst_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hρZ_smul, heZ_symm_smul]
    congr 1
    cases α with
    | inl i =>
      dsimp only [Sum.elim_inl]
      rw [(hAmb i).2, eZ.symm_apply_apply]
    | inr i =>
      dsimp only [Sum.elim_inr]
      rw [(hExc i).2, eZ.symm_apply_apply]
  have hρZ_v0_deg : ∀ n ≥ r, (eZ.symm (ρ v₀).2.1).coeff n = 0 := by
    intro n hn
    rw [hρZ_v0, Finsupp.sum, hcoeff_sum]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [Polynomial.coeff_smul]
    cases α with
    | inl i =>
      simp only [Sum.elim_inl, Polynomial.coeff_C, if_neg (by omega : n ≠ 0), smul_zero]
    | inr i =>
      simp only [Sum.elim_inr, Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow,
        if_neg (by omega : n ≠ i.2.1.val + 1), smul_zero]
  -- Compute `eZ.symm e` and its top coefficient `coeff r = (-1)^r`.
  have hnegX_pow : ∀ m : ℕ, (-Polynomial.X : Polynomial HZ) ^ m =
      Polynomial.C ((-1 : HZ) ^ m) * Polynomial.X ^ m := by
    have hneg_mul : ∀ (a b : Polynomial HZ), (-a) * b = -(a * b) := fun a b =>
      eq_neg_of_add_eq_zero_left (by rw [← add_mul, neg_add_cancel, zero_mul])
    have hmul_neg : ∀ (a b : Polynomial HZ), a * (-b) = -(a * b) := fun a b =>
      eq_neg_of_add_eq_zero_left (by rw [← mul_add, neg_add_cancel, mul_zero])
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc (-Polynomial.X : Polynomial HZ) ^ (m + 1)
          = (-Polynomial.X) ^ m * (-Polynomial.X) := pow_succ _ m
        _ = (Polynomial.C ((-1 : HZ) ^ m) * Polynomial.X ^ m) * (-Polynomial.X) := by rw [ih]
        _ = -((Polynomial.C ((-1 : HZ) ^ m) * Polynomial.X ^ m) * Polynomial.X) := hmul_neg _ _
        _ = -(Polynomial.C ((-1 : HZ) ^ m) * (Polynomial.X ^ m * Polynomial.X)) := by rw [mul_assoc]
        _ = (-Polynomial.C ((-1 : HZ) ^ m)) * (Polynomial.X ^ m * Polynomial.X) := (hneg_mul _ _).symm
        _ = Polynomial.C (-((-1 : HZ) ^ m)) * (Polynomial.X ^ m * Polynomial.X) := by rw [Polynomial.C_neg]
        _ = Polynomial.C ((-1 : HZ) ^ (m + 1)) * Polynomial.X ^ (m + 1) := by rw [pow_succ, pow_succ, mul_neg_one]
  have he_poly : eZ.symm e = ∑ a : Fin (r + 1), Polynomial.C (ch a) * (-Polynomial.X) ^ (r - a.val) := by
    dsimp only [e]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, map_pow, map_neg, ← heZC, ← heZX, eZ.symm_apply_apply, eZ.symm_apply_apply]
  have he_coeff_gt : ∀ n > r, (eZ.symm e).coeff n = 0 := by
    intro n hn
    rw [he_poly, hcoeff_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [hnegX_pow (r - a.val), ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow,
      if_neg (by omega : n ≠ r - a.val)]
  have he_coeff_r : (eZ.symm e).coeff r = (-1 : HZ) ^ r := by
    rw [he_poly, hcoeff_sum, Finset.sum_eq_single (0 : Fin (r + 1))]
    · simp only [Fin.val_zero, Nat.sub_zero, hch0, Polynomial.C_1, one_mul]
      rw [hnegX_pow r, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro a _ ha0
      have hne : r ≠ r - a.val := by
        have : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha0 (Fin.ext h0))
        omega
      rw [hnegX_pow (r - a.val), ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, if_neg hne]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  -- Deduce `cG = 0` from degree comparison.
  have hcG0 : cG = 0 := by
    have hpoly : -eZ.symm (ρ v₀).2.1 = eZ.symm e * eZ.symm cG := by
      rw [← map_neg, hresZ, map_mul]
    suffices h0 : eZ.symm cG = 0 by
      exact eZ.symm.injective (h0.trans (map_zero _).symm)
    by_contra hne
    let m := (eZ.symm cG).natDegree
    have htop0 : (eZ.symm e * eZ.symm cG).coeff (r + m) = 0 := by
      rw [← hpoly, Polynomial.coeff_neg, hρZ_v0_deg (r + m) (by omega), neg_zero]
    rw [Polynomial.coeff_mul] at htop0
    have hsingle : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (r + m),
        (eZ.symm e).coeff x.1 * (eZ.symm cG).coeff x.2 =
        (eZ.symm e).coeff r * (eZ.symm cG).coeff m := by
      refine Finset.sum_eq_single (r, m) ?_ ?_
      · rintro ⟨i, j⟩ hij hne_rm
        have hsum : i + j = r + m := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        by_cases hi : i > r
        · rw [he_coeff_gt i hi, zero_mul]
        · have hj : j > m := by
            have : i ≠ r := fun h => hne_rm (Prod.ext h (by omega))
            omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, mul_zero]
      · intro hnot
        exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim
    rw [hsingle, he_coeff_r] at htop0
    have hlead : (eZ.symm cG).coeff m = 0 := by
      have hmul := congrArg (fun x : HZ => (-1 : HZ) ^ r * x) htop0
      rw [mul_zero, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at hmul
      exact hmul
    exact Polynomial.leadingCoeff_ne_zero.mpr hne hlead
  -- Hence `eZ.symm (ρ v₀).2.1 = 0`, killing all `coeffs (Sum.inr _)`.
  have hρZ_v0_zero : eZ.symm (ρ v₀).2.1 = 0 := by
    rw [hcG0, mul_zero, neg_eq_zero] at hresZ
    rw [hresZ, map_zero]
  have hcoeffs_inr : ∀ i : Σ d, Fin (r - 1) × ιZ d, coeffs (Sum.inr i) = 0 := by
    rintro ⟨q, ℓ, j⟩
    have hc : (eZ.symm (ρ v₀).2.1).coeff (ℓ.val + 1) = 0 := by
      rw [hρZ_v0_zero, Polynomial.coeff_zero]
    rw [hρZ_v0, Finsupp.sum, hcoeff_sum] at hc
    have hdeg_q := congrArg (fun f : HZ => f q) hc
    rw [DirectSum.sum_apply, DirectSum.zero_apply] at hdeg_q
    let gZ : ιZ q →₀ ℂ := Finsupp.onFinset
      (coeffs.support.biUnion fun α => match α with
        | Sum.inr ⟨q', ℓ', j'⟩ => if hq' : q' = q then {hq' ▸ j'} else ∅
        | Sum.inl _ => ∅)
      (fun j' => coeffs (Sum.inr ⟨q, ℓ, j'⟩) * (-1 : ℂ) ^ ℓ.val)
      (by
        intro j' hj'
        have hne : coeffs (Sum.inr ⟨q, ℓ, j'⟩) ≠ 0 := by
          intro h0; exact hj' (by simp [h0])
        refine Finset.mem_biUnion.mpr ⟨Sum.inr ⟨q, ℓ, j'⟩, Finsupp.mem_support_iff.mpr hne, ?_⟩
        simp)
    have hlin : Finsupp.linearCombination ℂ (bZ q) gZ = 0 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      rw [← hdeg_q]
      refine Finset.sum_bij_ne_zero (fun j' _ _ => Sum.inr ⟨q, ℓ, j'⟩) ?_ ?_ ?_ ?_
      · intro j' hj' _
        have hne : coeffs (Sum.inr ⟨q, ℓ, j'⟩) ≠ 0 := by
          intro h0
          have := Finsupp.mem_support_iff.mp hj'
          simp [gZ, h0] at this
        exact Finsupp.mem_support_iff.mpr hne
      · intro j₁ _ _ j₂ _ _ heq
        exact (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj heq)).2)).2
      · intro α hα hnz
        cases α with
        | inl i =>
          exfalso; apply hnz
          simp only [Sum.elim_inl, Polynomial.coeff_smul, Polynomial.coeff_C,
            if_neg (Nat.succ_ne_zero ℓ.val), smul_zero, DirectSum.zero_apply]
        | inr i =>
          rcases i with ⟨q', ℓ', j'⟩
          by_cases hℓ : ℓ' = ℓ
          · subst hℓ
            by_cases hq' : q' = q
            · subst hq'
              refine ⟨j', ?_, ?_, rfl⟩
              · rw [Finsupp.mem_support_iff]
                intro h0
                apply hnz
                have hc0 : coeffs (Sum.inr ⟨q', ℓ', j'⟩) = 0 := by
                  have hne1 : ((-1 : ℂ) ^ ℓ'.val) ≠ 0 := pow_ne_zero _ (by norm_num)
                  exact (mul_eq_zero.mp (by simpa [gZ] using h0)).resolve_right hne1
                simp [hc0]
              · intro h0
                apply hnz
                simp only [gZ, Finsupp.onFinset_apply] at h0
                simp only [Sum.elim_inr, Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow,
                  ↓reduceIte, smul_smul, φZ]
                rw [← DirectSum.lof_eq_of ℂ, ← map_smul (DirectSum.lof ℂ ℕ _ q'),
                  DirectSum.lof_eq_of, DirectSum.of_eq_same]
                exact h0
            · exfalso; apply hnz
              simp only [Sum.elim_inr, Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow,
                ↓reduceIte, smul_smul, φZ]
              rw [← DirectSum.lof_eq_of ℂ, ← map_smul (DirectSum.lof ℂ ℕ _ q'),
                DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hq')]
          · exfalso; apply hnz
            have hne : ℓ.val + 1 ≠ ℓ'.val + 1 := fun h => hℓ (Fin.ext (by omega))
            simp only [Sum.elim_inr, Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow,
              if_neg hne, smul_zero, DirectSum.zero_apply]
      · intro j' _ _
        simp only [gZ, Finsupp.onFinset_apply, Sum.elim_inr, Polynomial.coeff_smul,
          Polynomial.coeff_C_mul_X_pow, ↓reduceIte, smul_smul, φZ]
        rw [← DirectSum.lof_eq_of ℂ, ← map_smul (DirectSum.lof ℂ ℕ _ q),
          DirectSum.lof_eq_of, DirectSum.of_eq_same]
    have hgZ0 : gZ = 0 :=
      (linearIndependent_iff.mp (bZ q).linearIndependent) gZ hlin
    have hval := congrFun (congrArg DFunLike.coe hgZ0) j
    simp only [gZ, Finsupp.onFinset_apply, Finsupp.coe_zero, Pi.zero_apply] at hval
    exact (mul_eq_zero.mp hval).resolve_right (pow_ne_zero _ (by norm_num))
  -- Restrict `u - v₀ = push.1 qG + push.2.1 aG` to `X` and kill all `coeffs (Sum.inl _)`.
  have hresX : (ρ v₀).1 = borelLambda (ComplexPoint X.over) ℂ * aG := by
    have h1 := congrArg (fun x => (ρ x).1) hker
    dsimp only [ρ] at h1 ⊢
    simp only [hcG0, map_zero, add_zero, map_sub, map_add, Prod.fst_sub, Prod.fst_add, huX,
      zero_sub, hGysin0.1, hSupp.2.2.2.2.2.1 aG, zero_add] at h1
    have h1' : -((masterBorelRestriction (R := ℂ) X.over I g) v₀).1 =
        -(borelLambda (ComplexPoint X.over) ℂ * aG) :=
      h1.trans (neg_mul (borelLambda (ComplexPoint X.over) ℂ) aG)
    exact neg_inj.mp h1'
  have hκX_v0 : κX v₀ = 0 :=
    kirwanMapX_eq_zero_of_restriction_eq_lambda_mul X.over I g v₀ aG hresX
  have hcoeffs_inl : ∀ i : Σ d, ιX d, coeffs (Sum.inl i) = 0 := by
    rintro ⟨q, j⟩
    have hdeg_q := congrArg (fun f : HX => f q) hκX_v0
    dsimp only [v₀] at hdeg_q
    rw [Finsupp.sum, map_sum, DirectSum.sum_apply, DirectSum.zero_apply] at hdeg_q
    let gX : ιX q →₀ ℂ := Finsupp.onFinset
      (coeffs.support.biUnion fun α => match α with
        | Sum.inl ⟨q', j'⟩ => if hq' : q' = q then {hq' ▸ j'} else ∅
        | Sum.inr _ => ∅)
      (fun j' => coeffs (Sum.inl ⟨q, j'⟩))
      (by
        intro j' hj'
        refine Finset.mem_biUnion.mpr ⟨Sum.inl ⟨q, j'⟩, Finsupp.mem_support_iff.mpr hj', ?_⟩
        simp)
    have hlin : Finsupp.linearCombination ℂ (bX q) gX = 0 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      rw [← hdeg_q]
      refine Finset.sum_bij_ne_zero (fun j' _ _ => Sum.inl ⟨q, j'⟩) ?_ ?_ ?_ ?_
      · intro j' hj' _
        exact Finsupp.mem_support_iff.mpr (by simpa [gX] using Finsupp.mem_support_iff.mp hj')
      · intro j₁ _ _ j₂ _ _ heq
        exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj heq)).2
      · intro α hα hnz
        cases α with
        | inr i =>
          exfalso; apply hnz
          simp [hcoeffs_inr i]
        | inl i =>
          rcases i with ⟨q', j'⟩
          by_cases hq' : q' = q
          · subst hq'
            refine ⟨j', ?_, ?_, rfl⟩
            · rw [Finsupp.mem_support_iff]
              simpa [gX] using Finsupp.mem_support_iff.mp hα
            · intro h0; apply hnz
              rw [Sum.elim_inl, map_smul, (hAmb ⟨q', j'⟩).1, DirectSum.smul_apply]
              simpa [gX, φX] using h0
          · exfalso; apply hnz
            rw [Sum.elim_inl, map_smul, (hAmb ⟨q', j'⟩).1, DirectSum.smul_apply]
            simp [φX, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hq')]
      · intro j' _ _
        rw [Sum.elim_inl, map_smul, (hAmb ⟨q, j'⟩).1, DirectSum.smul_apply]
        simp [gX, φX]
    have hgX0 : gX = 0 :=
      (linearIndependent_iff.mp (bX q).linearIndependent) gX hlin
    simpa [gX] using congrFun (congrArg DFunLike.coe hgX0) j
  -- Hence `coeffs = 0`, `v₀ = 0`, and `κT u = 0`.
  have hcoeffs0 : coeffs = 0 := by
    ext α
    cases α with
    | inl i => exact hcoeffs_inl i
    | inr i => exact hcoeffs_inr i
  have hv₀0 : v₀ = 0 := by simp [v₀, hcoeffs0]
  rw [← hv₀_κT, hv₀0, map_zero]

/-- If the center restriction `ρZ v` has `λ`-degree at most `r - 1`, then every homogeneous graded
component of `v` also has center restriction of `λ`-degree at most `r - 1`. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.0.HodgeAtoms.iritaniColumns_homogeneous_deg_reduction"]
theorem iritaniColumns_homogeneous_deg_reduction
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ)
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
    let H := BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ
    ∀ (eZ : Polynomial HZ ≃+* BorelCohomologyRing (ComplexPoint Z[X.over,I]) ℂ),
      eZ Polynomial.X = borelLambda (ComplexPoint Z[X.over,I]) ℂ →
      (∀ a, eZ (Polynomial.C a) = ordinaryToBorelCohomology (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) a) →
      ∀ (v : H),
        (eZ.symm ((masterBorelRestriction (R := ℂ) X.over I g v).2.1)).natDegree ≤ r - 1 →
        ∀ d : ℕ,
          (eZ.symm ((masterBorelRestriction (R := ℂ) X.over I g
            (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) k : Type)) d (v d))).2.1)).natDegree ≤ r - 1 := by
  classical
  dsimp only
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  intro eZ heZX heZC v hvDeg d
  let HZ := OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ
  have hcoeff_sum : ∀ {α : Type} (s : Finset α) (f : α → Polynomial HZ) (n : ℕ),
      (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
    intro α s f n
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  let ρZ : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ →+* BorelCohomologyRing (ComplexPoint Z[X.over,I]) ℂ :=
    (RingHom.fst _ _).comp ((RingHom.snd _ _).comp (masterBorelRestriction (R := ℂ) X.over I g).toRingHom)
  -- Helper: `eZ (C (DirectSum.of m u) * X^j)` is pure of degree `m + 2 * j`.
  have heZ_mon : ∀ (m j : ℕ) (u : Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) m) (n : ℕ),
      n ≠ m + 2 * j →
      (eZ (Polynomial.C (DirectSum.of _ m u) * Polynomial.X ^ j)) n = 0 := by
    intro m j u n hn
    rw [map_mul, map_pow, heZC, heZX]
    have hpow := borelLambda_pow_mul_ordinary (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) m j (m + 2 * j) (by omega) u
    rw [hpow]
    exact DirectSum.of_eq_of_ne _ _ _ hn
  -- Pure degree-`d'` elements under `eZ` have only `(m, j)` terms with `m + 2 * j = d'`.
  have hgrad : ∀ (d' : ℕ) (f : Polynomial HZ),
      (∀ n ≠ d', (eZ f) n = 0) →
      ∀ (j m : ℕ), m + 2 * j ≠ d' → (f.coeff j) m = 0 := by
    intro d' f hf_pure j m hmj
    let fGood : Polynomial HZ :=
      ∑ a ∈ f.support, ∑ b ∈ (f.coeff a).support with b + 2 * a = d',
        Polynomial.C (DirectSum.of _ b ((f.coeff a) b)) * Polynomial.X ^ a
    let fBad : Polynomial HZ :=
      ∑ a ∈ f.support, ∑ b ∈ (f.coeff a).support with b + 2 * a ≠ d',
        Polynomial.C (DirectSum.of _ b ((f.coeff a) b)) * Polynomial.X ^ a
    have hsplit : fGood + fBad = f := by
      dsimp only [fGood, fBad]
      rw [← Finset.sum_add_distrib]
      trans ∑ a ∈ f.support, Polynomial.C (f.coeff a) * Polynomial.X ^ a
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_filter_add_sum_filter_not, ← Finset.sum_mul, ← map_sum,
          DirectSum.sum_support_of (f.coeff a)]
      · simpa [Polynomial.C_mul_X_pow_eq_monomial] using (Polynomial.as_sum_support f).symm
    have hGood0 : ∀ n ≠ d', (eZ fGood) n = 0 := by
      intro n hn
      dsimp only [fGood]
      rw [map_sum, DirectSum.sum_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [map_sum, DirectSum.sum_apply]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbd : b + 2 * a = d' := (Finset.mem_filter.mp hb).2
      exact heZ_mon b a _ n (by omega)
    have hBad0 : (eZ fBad) d' = 0 := by
      dsimp only [fBad]
      rw [map_sum, DirectSum.sum_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [map_sum, DirectSum.sum_apply]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbd : b + 2 * a ≠ d' := (Finset.mem_filter.mp hb).2
      exact heZ_mon b a _ d' (Ne.symm hbd)
    have hfBad_zero : fBad = 0 := by
      apply eZ.injective
      rw [map_zero]
      ext n
      by_cases hn : n = d'
      · subst hn; exact hBad0
      · have h1 := congrArg (fun x => (eZ x) n) hsplit
        rw [map_add, DirectSum.add_apply, hGood0 n hn, zero_add, hf_pure n hn] at h1
        exact h1
    by_cases hj : j ∈ f.support
    · by_cases hm : m ∈ (f.coeff j).support
      · have hbad_jm : (fBad.coeff j) m = (f.coeff j) m := by
          dsimp only [fBad]
          rw [hcoeff_sum, Finset.sum_eq_single j]
          · rw [hcoeff_sum, DirectSum.sum_apply, Finset.sum_eq_single m]
            · simp [Polynomial.coeff_C_mul_X_pow]
            · intro b _ hbm
              simp [Polynomial.coeff_C_mul_X_pow, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hbm)]
            · intro hnot
              exact (hnot (Finset.mem_filter.mpr ⟨hm, hmj⟩)).elim
          · intro a _ haj
            rw [hcoeff_sum]
            have hz0 : ∑ b ∈ (f.coeff a).support with b + 2 * a ≠ d',
                (Polynomial.C (DirectSum.of _ b ((f.coeff a) b)) * Polynomial.X ^ a).coeff j = 0 := by
              refine Finset.sum_eq_zero fun b _ => ?_
              simp [Polynomial.coeff_C_mul_X_pow, Ne.symm haj]
            rw [hz0]
          · intro hnot; exact (hnot hj).elim
        rw [hfBad_zero, Polynomial.coeff_zero, DirectSum.zero_apply] at hbad_jm
        exact hbad_jm.symm
      · exact DFinsupp.notMem_support_iff.mp hm
    · rw [Polynomial.notMem_support_iff.mp hj, DirectSum.zero_apply]
  -- Each graded component `f_d' := eZ.symm (ρZ (DirectSum.of _ d' (v d')))` is pure of degree `d'`.
  let fComp (d' : ℕ) : Polynomial HZ :=
    eZ.symm (ρZ (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) k : Type)) d' (v d')))
  have hfComp_grad : ∀ (d' j m : ℕ), m + 2 * j ≠ d' → ((fComp d').coeff j) m = 0 := by
    intro d'
    refine hgrad d' (fComp d') fun n hn => ?_
    dsimp only [fComp]
    rw [eZ.apply_symm_apply]
    have hres := congrArg (fun x => x.2.1) (masterBorelRestriction_apply (R := ℂ) X.over I g
      (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) k : Type)) d' (v d')))
    dsimp only at hres
    change (masterBorelRestriction (R := ℂ) X.over I g _).2.1 n = 0
    rw [hres]
    have hpb := borelCohomologyRingPullback_apply_of (R := ℂ) (Point.continuousMap g.centerComponent)
      (masterFixedInclusion_equivariant g Limits.coprod.inr (iF := g.centerComponent) (by simp))
      d' (v d')
    rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of] at hpb
    rw [hpb]
    exact DirectSum.of_eq_of_ne _ _ _ hn
  have hsum_v : eZ.symm (ρZ v) = ∑ d' ∈ v.support, fComp d' := by
    have hv : ∑ d' ∈ v.support, DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) k : Type)) d' (v d') = v :=
      DirectSum.sum_support_of v
    conv_lhs => rw [← hv]
    rw [map_sum, map_sum]
  by_cases hd : d ∈ v.support
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    ext m
    by_cases hmj : m + 2 * j = d
    · have htot0 : (eZ.symm (ρZ v)).coeff j = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hvDeg hj)
      rw [hsum_v, hcoeff_sum] at htot0
      have htot_m := congrArg (fun x : HZ => x m) htot0
      rw [DirectSum.sum_apply, DirectSum.zero_apply, Finset.sum_eq_single d] at htot_m
      · exact htot_m
      · intro d' _ hd'
        exact hfComp_grad d' j m (by omega)
      · intro hnot; exact (hnot hd).elim
    · exact hfComp_grad d j m hmj
  · have hv0 : v d = 0 := DFinsupp.notMem_support_iff.mp hd
    change (fComp d).natDegree ≤ r - 1
    simp only [fComp, hv0, map_zero, Polynomial.natDegree_zero]
    exact Nat.zero_le _

end HodgeAtoms
