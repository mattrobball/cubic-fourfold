module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.masterNormalChernClass
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.shift
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.api
import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.borelLoopPullback.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api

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

attribute [local irreducible] masterFourierSourceFiltration CompletedFourierProjections

open scoped Classical in
/-- One-step multiplicative cocycle identities for `iritaniChernMultiplier` under
`localizedBorelTranslate Y htriv 1` on nonnegative and nonpositive integer arguments. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.0.HodgeAtoms.iritaniColumns_chern_cocycle"]
private theorem iritaniColumns_chern_cocycle
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (htriv : ∀ (t : ℂˣ) (y : Y), t • y = y)
    (fac : ℤ → (Subring.center (LocalizedBorelLoopCohomology Y ℂ))ˣ) :
    ((∀ c : ℤ, localizedBorelTranslate Y htriv 1 (fac c).1.1 = (fac (c + 1)).1.1) →
      ∀ m : ℕ,
        (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology Y ℂ)) fac 1).1.1 *
          localizedBorelTranslate Y htriv 1
            (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology Y ℂ)) fac (m : ℤ)).1.1 =
        (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology Y ℂ)) fac ((m + 1 : ℕ) : ℤ)).1.1) ∧
    ((∀ c : ℤ, localizedBorelTranslate Y htriv 1 (fac c).1.1 = (fac (c - 1)).1.1) →
      ∀ m : ℕ,
        (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology Y ℂ)) fac (-1)).1.1 *
          localizedBorelTranslate Y htriv 1
            (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology Y ℂ)) fac (-(m : ℤ))).1.1 =
        (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology Y ℂ)) fac (-((m + 1 : ℕ) : ℤ))).1.1) := by
  classical
  let : CommGroup (Subring.center (LocalizedBorelLoopCohomology Y ℂ))ˣ :=
    { (inferInstance : Group (Subring.center (LocalizedBorelLoopCohomology Y ℂ))ˣ) with
      mul_comm := fun a b => Units.ext (Subtype.ext (Subring.mem_center_iff.mp a.1.2 b.1.1).symm) }
  have hprod_Ioc_pos : ∀ {G : Type} [CommGroup G] (f : ℤ → G) (m : ℕ),
      f 1 * (∏ c ∈ Finset.Ioc 0 (m : ℤ), f (c + 1)) = ∏ c ∈ Finset.Ioc 0 ((m + 1 : ℕ) : ℤ), f c := by
    intro G _ f m
    have hsplit : Finset.Ioc (0 : ℤ) ((m + 1 : ℕ) : ℤ) =
        insert 1 ((Finset.Ioc (0 : ℤ) (m : ℤ)).map ⟨(· + 1), add_left_injective 1⟩) := by
      ext c
      simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨hc0, hcm⟩
        by_cases h1 : c = 1
        · exact Or.inl h1
        · exact Or.inr ⟨c - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨u, ⟨hu0, hum⟩, rfl⟩) <;> omega
    rw [hsplit, Finset.prod_insert (by simp), Finset.prod_map]; rfl
  have hprod_Ioc_neg : ∀ {G : Type} [CommGroup G] (f : ℤ → G) (m : ℕ),
      f 0 * (∏ c ∈ Finset.Ioc (-(m : ℤ)) 0, f (c - 1)) = ∏ c ∈ Finset.Ioc (-((m + 1 : ℕ) : ℤ)) 0, f c := by
    intro G _ f m
    have hsplit : Finset.Ioc (-((m + 1 : ℕ) : ℤ)) (0 : ℤ) =
        insert 0 ((Finset.Ioc (-(m : ℤ)) (0 : ℤ)).map ⟨(· - 1), sub_left_injective⟩) := by
      ext c
      simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨hcm, hc0⟩
        by_cases h0 : c = 0
        · exact Or.inl h0
        · exact Or.inr ⟨c + 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨u, ⟨hum, hu0⟩, rfl⟩) <;> omega
    rw [hsplit, Finset.prod_insert (by simp; omega), Finset.prod_map]; rfl
  constructor
  · intro hfac_tr m
    let m1 := iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology Y ℂ)) fac 1
    let mj := iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology Y ℂ)) fac (m : ℤ)
    let mj1 := iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology Y ℂ)) fac ((m + 1 : ℕ) : ℤ)
    have h1 : m1 = (fac 1)⁻¹ := by
      dsimp only [m1, iritaniChernMultiplier]
      rw [if_neg (by omega), if_neg (by omega)]
      congr 1
      have : Finset.Ioc (0 : ℤ) 1 = {1} := by ext c; simp; omega
      rw [this, Finset.prod_singleton]
    have hj1 : mj1 = (∏ c ∈ Finset.Ioc (0 : ℤ) ((m + 1 : ℕ) : ℤ), fac c)⁻¹ := by
      dsimp only [mj1, iritaniChernMultiplier]; rw [if_neg (by omega), if_neg (by omega)]
    have hprod_inv : ∀ (u : (Subring.center (LocalizedBorelLoopCohomology Y ℂ))ˣ),
        (u⁻¹).1.1 * u.1.1 = 1 := fun u => by
      rw [← Subring.coe_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, OneMemClass.coe_one]
    let P_all : (Subring.center (LocalizedBorelLoopCohomology Y ℂ))ˣ :=
      ∏ c ∈ Finset.Ioc (0 : ℤ) ((m + 1 : ℕ) : ℤ), fac c
    have htr_prod : ∀ s : Finset ℤ,
        localizedBorelTranslate Y htriv 1 ((∏ c ∈ s, fac c).1.1) = (∏ c ∈ s, fac (c + 1)).1.1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Units.val_mul, Subring.coe_mul,
          Units.val_mul, Subring.coe_mul, map_mul, hfac_tr a, ih]
    have hP_eq : P_all.1.1 = (fac 1).1.1 * localizedBorelTranslate Y htriv 1 ((∏ c ∈ Finset.Ioc (0 : ℤ) (m : ℤ), fac c).1.1) := by
      rw [htr_prod]
      exact ((congrArg (fun u : (Subring.center _)ˣ => u.1.1) (hprod_Ioc_pos fac m)).symm).trans
        (by rw [Units.val_mul, Subring.coe_mul])
    have hmj_mul : mj.1.1 * (∏ c ∈ Finset.Ioc (0 : ℤ) (m : ℤ), fac c).1.1 = 1 := by
      by_cases hm0 : m = 0
      · subst hm0
        have hI : Finset.Ioc (0 : ℤ) 0 = ∅ := by ext c; simp
        simp [mj, iritaniChernMultiplier, hI]
      · have : mj = (∏ c ∈ Finset.Ioc (0 : ℤ) (m : ℤ), fac c)⁻¹ := by
          dsimp only [mj, iritaniChernMultiplier]; rw [if_neg (by omega), if_neg (by omega)]
        rw [this]; exact hprod_inv _
    have hprod_lhs : (m1.1.1 * localizedBorelTranslate Y htriv 1 mj.1.1) * P_all.1.1 = 1 := by
      rw [hP_eq, h1]
      have hc : Commute (localizedBorelTranslate Y htriv 1 mj.1.1) (fac 1).1.1 :=
        Subring.mem_center_iff.mp (fac 1).1.2 _
      calc ((fac 1)⁻¹).1.1 * localizedBorelTranslate Y htriv 1 mj.1.1 *
            ((fac 1).1.1 * localizedBorelTranslate Y htriv 1 (∏ c ∈ Finset.Ioc 0 (m : ℤ), fac c).1.1)
          = ((fac 1)⁻¹).1.1 * ((localizedBorelTranslate Y htriv 1 mj.1.1 * (fac 1).1.1) *
            localizedBorelTranslate Y htriv 1 (∏ c ∈ Finset.Ioc 0 (m : ℤ), fac c).1.1) := by simp only [mul_assoc]
        _ = ((fac 1)⁻¹).1.1 * (((fac 1).1.1 * localizedBorelTranslate Y htriv 1 mj.1.1) *
            localizedBorelTranslate Y htriv 1 (∏ c ∈ Finset.Ioc 0 (m : ℤ), fac c).1.1) := by rw [hc.eq]
        _ = (((fac 1)⁻¹).1.1 * (fac 1).1.1) *
            localizedBorelTranslate Y htriv 1 (mj.1.1 * (∏ c ∈ Finset.Ioc 0 (m : ℤ), fac c).1.1) := by
              rw [map_mul]; simp only [mul_assoc]
        _ = 1 := by rw [hprod_inv, hmj_mul, map_one, one_mul]
    calc m1.1.1 * localizedBorelTranslate Y htriv 1 mj.1.1
        = (m1.1.1 * localizedBorelTranslate Y htriv 1 mj.1.1) * (P_all.1.1 * (P_all⁻¹).1.1) := by
            have hinv : P_all.1.1 * (P_all⁻¹).1.1 = 1 := by
              rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, OneMemClass.coe_one]
            rw [hinv, mul_one]
      _ = ((m1.1.1 * localizedBorelTranslate Y htriv 1 mj.1.1) * P_all.1.1) * (P_all⁻¹).1.1 := by simp only [mul_assoc]
      _ = mj1.1.1 := by rw [hprod_lhs, one_mul, hj1]
  · intro hfac_tr m
    have htr_prod : ∀ s : Finset ℤ,
        localizedBorelTranslate Y htriv 1 ((∏ c ∈ s, fac c).1.1) = (∏ c ∈ s, fac (c - 1)).1.1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Units.val_mul, Subring.coe_mul,
          Units.val_mul, Subring.coe_mul, map_mul, hfac_tr a, ih]
    have hm1 : iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology Y ℂ)) fac (-1) = fac 0 := by
      dsimp only [iritaniChernMultiplier]; rw [if_pos (by omega)]
      have : Finset.Ioc (-1 : ℤ) 0 = {0} := by ext c; simp; omega
      rw [this, Finset.prod_singleton]
    have hmj : iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology Y ℂ)) fac (-(m : ℤ)) =
        ∏ c ∈ Finset.Ioc (-(m : ℤ)) 0, fac c := by
      by_cases hm0 : m = 0
      · subst hm0
        have : Finset.Ioc (0 : ℤ) 0 = ∅ := by ext c; simp
        simp [iritaniChernMultiplier, this]
      · dsimp only [iritaniChernMultiplier]; rw [if_pos (by omega)]
    have hmj1 : iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology Y ℂ)) fac (-((m + 1 : ℕ) : ℤ)) =
        ∏ c ∈ Finset.Ioc (-((m + 1 : ℕ) : ℤ)) 0, fac c := by
      dsimp only [iritaniChernMultiplier]; rw [if_pos (by omega)]
    rw [hm1, hmj, hmj1, htr_prod]
    have hmul : (fac 0).1.1 * (∏ c ∈ Finset.Ioc (-(m : ℤ)) 0, fac (c - 1)).1.1 =
        (fac 0 * ∏ c ∈ Finset.Ioc (-(m : ℤ)) 0, fac (c - 1)).1.1 := by
      rw [Units.val_mul, Subring.coe_mul]
    exact hmul.trans (congrArg (fun u : (Subring.center _)ˣ => u.1.1) (hprod_Ioc_neg fac m))

open scoped Classical in
/-- One-step multiplicative cocycle identities for the master normal Chern multipliers on the
three fixed loci `X`, `Z`, and `Bl_Z(X)` under `localizedBorelTranslate _ _ 1`. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.0.HodgeAtoms.iritaniColumns_master_normal_cocycles"]
private theorem iritaniColumns_master_normal_cocycles
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : ConnectedSpace X.over.left := inferInstance
    letI : Smooth X.over.hom := X.smooth
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
    let FX := ComplexPoint X.over
    let FZ := ComplexPoint Z[X.over,I]
    let Ft := ComplexPoint Bl[X.over,I]
    let factorX (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology FX ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).1.choose_spec.unit
    let factorZNeg (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology FZ ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit
    let factorZPos (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology FZ ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.1.choose_spec.unit
    let factorXt (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology Ft ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.2.choose_spec.unit
    (∀ j : ℕ,
      (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FX ℂ)) factorX 1).1.1 *
        localizedBorelTranslate FX (fun _ _ => rfl) 1
          (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FX ℂ)) factorX (j : ℤ)).1.1 =
      (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FX ℂ)) factorX ((j + 1 : ℕ) : ℤ)).1.1) ∧
    (∀ j : ℕ,
      (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FZ ℂ)) factorZNeg 1 *
        iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FZ ℂ)) factorZPos (-1)).1.1 *
        localizedBorelTranslate FZ (fun _ _ => rfl) 1
          (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FZ ℂ)) factorZNeg (j : ℤ) *
           iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FZ ℂ)) factorZPos (-(j : ℤ))).1.1 =
      (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FZ ℂ)) factorZNeg ((j + 1 : ℕ) : ℤ) *
       iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FZ ℂ)) factorZPos (-((j + 1 : ℕ) : ℤ))).1.1) ∧
    (∀ j : ℕ,
      (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology Ft ℂ)) factorXt (-1)).1.1 *
        localizedBorelTranslate Ft (fun _ _ => rfl) 1
          (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology Ft ℂ)) factorXt (-(j : ℤ))).1.1 =
      (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology Ft ℂ)) factorXt (-((j + 1 : ℕ) : ℤ))).1.1) := by
  classical
  dsimp only
  have : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  have : ConnectedSpace X.over.left := inferInstance
  have : ConnectedSpace I.subscheme := inferInstance
  have : Smooth X.over.hom := X.smooth
  have : IsProjective X.over.hom := X.projective
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  let : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  let FX := ComplexPoint X.over
  let FZ := ComplexPoint Z[X.over,I]
  let Ft := ComplexPoint Bl[X.over,I]
  let factorX (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology FX ℂ))ˣ :=
    (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).1.choose_spec.unit
  let factorZNeg (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology FZ ℂ))ˣ :=
    (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit
  let factorZPos (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology FZ ℂ))ˣ :=
    (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.1.choose_spec.unit
  let factorXt (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology Ft ℂ))ˣ :=
    (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.2.choose_spec.unit
  have htrans_lam : ∀ (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
      (htriv : ∀ (t : ℂˣ) (y : Y), t • y = y) (b : ℤ),
      localizedBorelTranslate Y htriv b (localizedLambda Y) =
        localizedLambda Y - (b : ℂ) • localizedZ Y := by
    intro Y _ _ _ htriv b
    rw [localizedLambda_def Y, localizedZ_def Y]
    have h1 := (trivialActionLocalizedHom_spec Y htriv).2.2.2.2.2.1 b
      (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) (MvPolynomial.X true))
    rw [← IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)] at h1
    rw [h1, (homogeneousParameterTranslationAlgEquiv_apply ℂ b).2.1,
      ← IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ),
      map_sub, map_mul, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply ℂ (MvPolynomial Bool ℂ), ← Algebra.smul_def]
  have htrans_z : ∀ (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
      (htriv : ∀ (t : ℂˣ) (y : Y), t • y = y) (b : ℤ),
      localizedBorelTranslate Y htriv b (localizedZ Y) = localizedZ Y := by
    intro Y _ _ _ htriv b
    rw [localizedZ_def Y]
    have h1 := (trivialActionLocalizedHom_spec Y htriv).2.2.2.2.2.1 b
      (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) (MvPolynomial.X false))
    rw [← IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)] at h1
    rw [h1, (homogeneousParameterTranslationAlgEquiv_apply ℂ b).2.2.1,
      ← IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)]
  have htrans_ord : ∀ (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
      (htriv : ∀ (t : ℂˣ) (y : Y), t • y = y) (b : ℤ) (a : OrdinaryCohomologyRing Y ℂ),
      localizedBorelTranslate Y htriv b (trivialActionLocalizedHom Y htriv (1 ⊗ₜ[ℂ] a)) =
        trivialActionLocalizedHom Y htriv (1 ⊗ₜ[ℂ] a) := by
    intro Y _ _ _ htriv b a
    rw [← (trivialActionLocalizedHom_spec Y htriv).2.1 (1 ⊗ₜ[ℂ] a),
      (trivialActionLocalizedHom_spec Y htriv).2.2.1 b 1 a, map_one]
  have htr_fX : ∀ c : ℤ,
      localizedBorelTranslate FX (fun _ _ => rfl) 1 (factorX c).1.1 = (factorX (c + 1)).1.1 := by
    intro c
    have hv : ∀ m : ℤ, (factorX m).1.1 = masterNormalFactorX X.over m := fun m =>
      congrArg Subtype.val ((masterNormalFactors_central_and_isUnit X.over I r hr codimension g m).1.choose_spec.unit_spec)
    rw [hv c, hv (c + 1), masterNormalFactorX_def, masterNormalFactorX_def, map_add, map_sub, map_zero,
      map_smul, htrans_lam FX (fun _ _ => rfl) 1, htrans_z FX (fun _ _ => rfl) 1,
      Int.cast_one, Int.cast_add, Int.cast_one, one_smul, add_smul, one_smul,
      zero_sub, zero_sub, sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_comm (localizedZ FX)]
  have htr_fZPos : ∀ c : ℤ,
      localizedBorelTranslate FZ (fun _ _ => rfl) 1 (factorZPos c).1.1 = (factorZPos (c - 1)).1.1 := by
    intro c
    have hv : ∀ m : ℤ, (factorZPos m).1.1 = masterNormalFactorZPos X.over I m := fun m =>
      congrArg Subtype.val ((masterNormalFactors_central_and_isUnit X.over I r hr codimension g m).2.2.1.choose_spec.unit_spec)
    rw [hv c, hv (c - 1), masterNormalFactorZPos_def, masterNormalFactorZPos_def, map_add, map_smul,
      htrans_lam FZ (fun _ _ => rfl) 1, htrans_z FZ (fun _ _ => rfl) 1, Int.cast_one]
    change localizedLambda FZ - (1 : ℂ) • localizedZ FZ + (c : ℂ) • localizedZ FZ =
      localizedLambda FZ + ((c - 1 : ℤ) : ℂ) • localizedZ FZ
    rw [Int.cast_sub, Int.cast_one, one_smul]
    have hsub : ((c : ℂ) - 1) • localizedZ FZ + (1 : ℂ) • localizedZ FZ = (c : ℂ) • localizedZ FZ := by
      rw [← add_smul, sub_add_cancel]
    rw [one_smul] at hsub
    rw [← hsub, add_comm (((c : ℂ) - 1) • localizedZ FZ), ← add_assoc, sub_add_cancel]
  have htr_fZNeg : ∀ c : ℤ,
      localizedBorelTranslate FZ (fun _ _ => rfl) 1 (factorZNeg c).1.1 = (factorZNeg (c + 1)).1.1 := by
    intro c
    have hv : ∀ m : ℤ, (factorZNeg m).1.1 =
        ∑ i : Fin (r + 1), embedOrdinaryToLocalized FZ _ *
          (-(localizedLambda FZ) + (m : ℂ) • localizedZ FZ) ^ (r - i.1) := fun m => by
      have hs := congrArg Subtype.val
        ((masterNormalFactors_central_and_isUnit X.over I r hr codimension g m).2.1.choose_spec.unit_spec)
      exact hs.trans (embedOrdinaryToLocalized_spec.2.1 FZ r _ m)
    rw [hv c, hv (c + 1), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_add, map_neg, map_smul, htrans_lam FZ (fun _ _ => rfl) 1,
      htrans_z FZ (fun _ _ => rfl) 1]
    congr 1
    · rw [embedOrdinaryToLocalized_spec.1 FZ]; exact htrans_ord FZ (fun _ _ => rfl) 1 _
    · congr 1
      rw [Int.cast_one, Int.cast_add, Int.cast_one, one_smul, add_smul, one_smul,
        sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_comm (localizedZ FZ)]
  have htr_fXt : ∀ c : ℤ,
      localizedBorelTranslate Ft (fun _ _ => rfl) 1 (factorXt c).1.1 = (factorXt (c - 1)).1.1 := by
    intro c
    have hv : ∀ m : ℤ, (factorXt m).1.1 = masterNormalFactorXt X.over I g m := fun m =>
      congrArg Subtype.val ((masterNormalFactors_central_and_isUnit X.over I r hr codimension g m).2.2.2.choose_spec.unit_spec)
    rw [hv c, hv (c - 1), embedOrdinaryToLocalized_spec.2.2 X.over I g c,
      embedOrdinaryToLocalized_spec.2.2 X.over I g (c - 1),
      map_add, map_add, map_neg, map_smul, htrans_lam Ft (fun _ _ => rfl) 1,
      htrans_z Ft (fun _ _ => rfl) 1]
    have hDfix : localizedBorelTranslate Ft (fun _ _ => rfl) 1
        (embedOrdinaryToLocalized Ft (DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g))) =
        embedOrdinaryToLocalized Ft (DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g)) := by
      rw [embedOrdinaryToLocalized_spec.1 Ft]; exact htrans_ord Ft (fun _ _ => rfl) 1 _
    rw [hDfix, Int.cast_one]
    change -(embedOrdinaryToLocalized Ft (DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g))) +
        (localizedLambda Ft - (1 : ℂ) • localizedZ Ft) + (c : ℂ) • localizedZ Ft =
      -(embedOrdinaryToLocalized Ft (DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g))) +
        localizedLambda Ft + ((c - 1 : ℤ) : ℂ) • localizedZ Ft
    rw [Int.cast_sub, Int.cast_one, one_smul]
    have hsub : ((c : ℂ) - 1) • localizedZ Ft + (1 : ℂ) • localizedZ Ft = (c : ℂ) • localizedZ Ft := by
      rw [← add_smul, sub_add_cancel]
    rw [one_smul] at hsub
    rw [← hsub, add_comm (((c : ℂ) - 1) • localizedZ Ft),
      add_assoc (-(embedOrdinaryToLocalized Ft (DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g)))),
      ← add_assoc (localizedLambda Ft - localizedZ Ft), sub_add_cancel, ← add_assoc]
  have hcocycle_X := (iritaniColumns_chern_cocycle FX (fun _ _ => rfl) factorX).1 htr_fX
  have hcocycle_ZNeg := (iritaniColumns_chern_cocycle FZ (fun _ _ => rfl) factorZNeg).1 htr_fZNeg
  have hcocycle_ZPos := (iritaniColumns_chern_cocycle FZ (fun _ _ => rfl) factorZPos).2 htr_fZPos
  have hcocycle_Xt := (iritaniColumns_chern_cocycle Ft (fun _ _ => rfl) factorXt).2 htr_fXt
  have hcomm : ∀ (u : (Subring.center (LocalizedBorelLoopCohomology FZ ℂ))ˣ)
      (x : LocalizedBorelLoopCohomology FZ ℂ), u.1.1 * x = x * u.1.1 :=
    fun u x => (Subring.mem_center_iff.mp u.1.2 x).symm
  have hrearr : ∀ (a b c d : LocalizedBorelLoopCohomology FZ ℂ), b * c = c * b →
      (a * b) * (c * d) = (a * c) * (b * d) := fun a b c d hbc => by
    rw [mul_assoc a b, ← mul_assoc b c d, hbc, mul_assoc c b d, ← mul_assoc a c]
  refine ⟨hcocycle_X, fun j => ?_, hcocycle_Xt⟩
  rw [Units.val_mul, Subring.coe_mul, Units.val_mul, Subring.coe_mul, Units.val_mul, Subring.coe_mul, map_mul]
  rw [hrearr _ _ _ _ (hcomm _ _), hcocycle_ZNeg j, hcocycle_ZPos j]

open scoped Classical in
/-- Iterating the pure cocharacter shift `j` times on a homogeneous master Fourier input of
weight `d` yields an input of weight `d + 2j` whose fixed-locus restrictions are obtained by
forward `localizedBorelTranslate (j : ℤ)`, multiplication by `multX j`, `multZ j`, `multXt j`
respectively, and reading the initial coefficient at `ℓ - xSub j` on `X`, at
`ℓ - ySub j` on `Z`, and at `ℓ` (no offset) on the blowup, for every bulk exponent `m`. -/
@[blueprint "iritani_columns_shift_iter_bulk"]
theorem iritaniColumns_shift_iter_bulk
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleW : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.AmpleRealDivisorClass C[X.over,I].blowUp)
    (h : DegenerationHyperplaneClasses g)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ))) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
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
    letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
    let lat := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice
      ℂ X.over I r hr codimension _ g
    let D := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses (W[X.over,I]).hom
    let J := Fin N ×ₗ ℕ
    let M := J →₀ ℕ
    let FX := ComplexPoint X.over
    let FZ := ComplexPoint Z[X.over,I]
    let Ft := ComplexPoint Bl[X.over,I]
    let L0 := masterOrdinaryCoordinateSubgroup
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup X.over.left ⧸
        (⨅ L : InvertibleSheaf X.over.left,
          (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing X.over.hom L).ker))
    let xSub (j : ℤ) : L0 := ⟨(0, ![j, 0, 0]), rfl⟩
    let ySub (j : ℤ) : L0 := ⟨(0, ![0, j, 0]), rfl⟩
    let factorX (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology FX ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).1.choose_spec.unit
    let factorZNeg (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology FZ ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit
    let factorZPos (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology FZ ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.1.choose_spec.unit
    let factorXt (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology Ft ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.2.choose_spec.unit
    let multX (j : ℤ) : LocalizedBorelLoopCohomology FX ℂ :=
      (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FX ℂ)) factorX j).1.1
    let multZ (j : ℤ) : LocalizedBorelLoopCohomology FZ ℂ :=
      (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FZ ℂ)) factorZNeg j *
       iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FZ ℂ)) factorZPos (-j)).1.1
    let multXt (j : ℤ) : LocalizedBorelLoopCohomology Ft ℂ :=
      (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology Ft ℂ)) factorXt (-j)).1.1
    let restriction := masterBorelRestrictionHom X.over I g
    ∀ (d : ℕ) (p : D → M → ((Fin N × ℕ) →₀ Polynomial ℂ))
        (R : M → localizedRationalGiventalSpace X.over I r hr codimension g ampleW),
        MasterFourierHomogeneousInput X I r hr codimension g ampleW N frame.basis frame.degree d p R →
        ∀ j : ℕ, ∃ (p_j : D → M → ((Fin N × ℕ) →₀ Polynomial ℂ))
          (R_j : M → localizedRationalGiventalSpace X.over I r hr codimension g ampleW),
          MasterFourierHomogeneousInput X I r hr codimension g ampleW N frame.basis frame.degree
            ((d : ℤ) + 2 * (j : ℤ)) p_j R_j ∧
          ∀ (m : M) (ℓ : L0),
            (restriction ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ampleW (R_j m)).coeff ℓ)).1 =
              multX (j : ℤ) * localizedBorelTranslate FX (fun _ _ => rfl) (j : ℤ)
                (restriction ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ampleW (R m)).coeff (ℓ - xSub (j : ℤ)))).1 ∧
            (restriction ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ampleW (R_j m)).coeff ℓ)).2.1 =
              multZ (j : ℤ) * localizedBorelTranslate FZ (fun _ _ => rfl) (j : ℤ)
                (restriction ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ampleW (R m)).coeff (ℓ - ySub (j : ℤ)))).2.1 ∧
            (restriction ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ampleW (R_j m)).coeff ℓ)).2.2 =
              multXt (j : ℤ) * localizedBorelTranslate Ft (fun _ _ => rfl) (j : ℤ)
                (restriction ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ampleW (R m)).coeff ℓ)).2.2 := by
  classical
  dsimp only
  have : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (Torus).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  have : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  have : ConnectedSpace X.over.left := inferInstance
  have : ConnectedSpace I.subscheme := inferInstance
  have : Smooth X.over.hom := X.smooth
  have : IsProjective X.over.hom := X.projective
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  let : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  let FX := ComplexPoint X.over
  let FZ := ComplexPoint Z[X.over,I]
  let Ft := ComplexPoint Bl[X.over,I]
  let L0 := masterOrdinaryCoordinateSubgroup
    (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left,
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing X.over.hom L).ker))
  let xSub (m : ℤ) : L0 := ⟨(0, ![m, 0, 0]), rfl⟩
  let ySub (m : ℤ) : L0 := ⟨(0, ![0, m, 0]), rfl⟩
  let restriction := masterBorelRestrictionHom X.over I g
  obtain ⟨hcocycle_X, hmultZ_coc, hcocycle_Xt⟩ :=
    iritaniColumns_master_normal_cocycles X I r hr codimension g
  have hm0 : ∀ (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
      (fac : ℤ → (Subring.center (LocalizedBorelLoopCohomology Y ℂ))ˣ),
      (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology Y ℂ)) fac 0).1.1 = 1 :=
    fun Y _ _ _ fac => by
      dsimp only [iritaniChernMultiplier]
      rw [if_neg (lt_irrefl (0 : ℤ)), if_pos rfl, Units.val_one, OneMemClass.coe_one]
  have h00 : (⟨(0, ![(0 : ℤ), 0, 0]), rfl⟩ : L0) = 0 :=
    Subtype.ext (Prod.ext rfl (funext fun i => by
      rcases i with ⟨_ | _ | _ | _, hk⟩
      · rfl
      · rfl
      · rfl
      · omega))
  have hxSub_add : ∀ a b : ℤ, xSub a + xSub b = xSub (a + b) := fun a b => by
    apply Subtype.ext
    rw [AddSubgroup.coe_add]
    apply Prod.ext
    · exact add_zero _
    · funext i
      rw [Prod.snd_add, Pi.add_apply]
      rcases i with ⟨_ | _ | _ | _, hk⟩
      · rfl
      · rfl
      · rfl
      · omega
  have hySub_add : ∀ a b : ℤ, ySub a + ySub b = ySub (a + b) := fun a b => by
    apply Subtype.ext
    rw [AddSubgroup.coe_add]
    apply Prod.ext
    · exact add_zero _
    · funext i
      rw [Prod.snd_add, Pi.add_apply]
      rcases i with ⟨_ | _ | _ | _, hk⟩
      · rfl
      · rfl
      · rfl
      · omega
  have h1j_all : ∀ j : ℕ, (1 : ℤ) + (j : ℤ) = ((j + 1 : ℕ) : ℤ) := fun j => by
    rw [Nat.cast_add, Nat.cast_one, add_comm]
  have hx_sub_all : ∀ (ℓ : L0) (j : ℕ), ℓ - xSub 1 - xSub (j : ℤ) = ℓ - xSub ((j + 1 : ℕ) : ℤ) :=
    fun ℓ j => by rw [sub_sub, hxSub_add, h1j_all]
  have hy_sub_all : ∀ (ℓ : L0) (j : ℕ), ℓ - ySub 1 - ySub (j : ℤ) = ℓ - ySub ((j + 1 : ℕ) : ℤ) :=
    fun ℓ j => by rw [sub_sub, hySub_add, h1j_all]
  intro d p R hR j
  induction j with
  | zero =>
    refine ⟨p, R, by rw [Nat.cast_zero, mul_zero, add_zero]; exact hR, fun m ℓ => ?_⟩
    rw [Nat.cast_zero, neg_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [hm0 FX _, one_mul, h00, sub_zero]
      exact ((trivialActionLocalizedHom_spec FX (fun _ _ => rfl)).2.2.2.1 _).symm
    · rw [Units.val_mul, Subring.coe_mul, hm0 FZ _, hm0 FZ _, one_mul, one_mul, h00, sub_zero]
      exact ((trivialActionLocalizedHom_spec FZ (fun _ _ => rfl)).2.2.2.1 _).symm
    · rw [hm0 Ft _, one_mul]
      exact ((trivialActionLocalizedHom_spec Ft (fun _ _ => rfl)).2.2.2.1 _).symm
  | succ j ih =>
    obtain ⟨p_j, R_j, hRj, hRes_j⟩ := ih
    obtain ⟨⟨p_next, R_next, hR_next, hword_eq⟩, _⟩ :=
      masterFourierHomogeneousInput_shift X I r hr codimension g ampleW N
        frame.basis frame.degree frame.homogeneous ((d : ℤ) + 2 * (j : ℤ)) p_j R_j hRj
    have hw_next : (d : ℤ) + 2 * (j : ℤ) + 2 = (d : ℤ) + 2 * ((j + 1 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_assoc]
    rw [hw_next] at hR_next
    refine ⟨p_next, R_next, hR_next, fun m ℓ => ?_⟩
    have hword_ℓ := congrFun (congrFun hword_eq ℓ) m
    rw [masterShiftedFourierWord_apply, masterShiftedFourierWord_apply, sub_zero] at hword_ℓ
    have hSpec0 := (masterPureCocharacterFixedRestrictionsSpec_def X.over I r hr codimension g ampleW 0 (R_next m) _).mp
      (masterPureCocharacterFixedRestrictions X.over I r hr codimension g ampleW 0 (R_next m))
    have hSpec1 := (masterPureCocharacterFixedRestrictionsSpec_def X.over I r hr codimension g ampleW 1 (R_j m) _).mp
      (masterPureCocharacterFixedRestrictions X.over I r hr codimension g ampleW 1 (R_j m))
    have h0_ℓ := hSpec0.2 ℓ
    have h1_ℓ := hSpec1.2 ℓ
    have hres_eq : restriction ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ampleW (R_next m)).coeff ℓ) =
        restriction ((iritaniGiventalShift X.over I r hr codimension g ampleW
          ((masterCurveCoordinates X.over I r hr codimension g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (R_j m)).val.coeff ℓ) := by
      refine Eq.trans ?_ (congrArg restriction hword_ℓ).symm
      apply Prod.ext
      · have h := h0_ℓ.1
        dsimp only at h
        rw [hm0 FX _, one_mul, h00, sub_zero] at h
        exact (h.trans ((trivialActionLocalizedHom_spec FX (fun _ _ => rfl)).2.2.2.1 _)).symm
      · apply Prod.ext
        · have h := h0_ℓ.2.1
          dsimp only at h
          rw [neg_zero, Units.val_mul, Subring.coe_mul, hm0 FZ _, hm0 FZ _,
            one_mul, one_mul, h00, sub_zero] at h
          exact (h.trans ((trivialActionLocalizedHom_spec FZ (fun _ _ => rfl)).2.2.2.1 _)).symm
        · have h := h0_ℓ.2.2
          rw [neg_zero, hm0 Ft _, one_mul] at h
          exact (h.trans ((trivialActionLocalizedHom_spec Ft (fun _ _ => rfl)).2.2.2.1 _)).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [congrArg Prod.fst hres_eq, h1_ℓ.1, (hRes_j m (ℓ - xSub 1)).1, map_mul,
        (trivialActionLocalizedHom_spec FX (fun _ _ => rfl)).2.2.2.2.1, hx_sub_all, h1j_all,
        ← mul_assoc, hcocycle_X j]
    · rw [congrArg (fun p => p.2.1) hres_eq, h1_ℓ.2.1, (hRes_j m (ℓ - ySub 1)).2.1, map_mul,
        (trivialActionLocalizedHom_spec FZ (fun _ _ => rfl)).2.2.2.2.1, hy_sub_all, h1j_all,
        ← mul_assoc, hmultZ_coc j]
    · rw [congrArg (fun p => p.2.2) hres_eq, h1_ℓ.2.2, (hRes_j m ℓ).2.2, map_mul,
        (trivialActionLocalizedHom_spec Ft (fun _ _ => rfl)).2.2.2.2.1, h1j_all,
        ← mul_assoc, hcocycle_Xt j]

open scoped Classical in
/-- Iterating the pure cocharacter shift `j` times on a homogeneous master Fourier input of
weight `d` yields an input of weight `d + 2j` whose fixed-locus restrictions are obtained by
forward `localizedBorelTranslate (j : ℤ)`, multiplication by `multX j`, `multZ j`, `multXt j`
respectively, and reading the initial coefficient at `ℓ - xSub j` on `X`, at
`ℓ - ySub j` on `Z`, and at `ℓ` (no offset) on the blowup. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.0.HodgeAtoms.iritaniColumns_shift_iter"]
theorem iritaniColumns_shift_iter
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleW : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.AmpleRealDivisorClass C[X.over,I].blowUp)
    (h : DegenerationHyperplaneClasses g)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ))) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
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
    letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
    let lat := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice
      ℂ X.over I r hr codimension _ g
    let D := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses (W[X.over,I]).hom
    let J := Fin N ×ₗ ℕ
    let M := J →₀ ℕ
    let FX := ComplexPoint X.over
    let FZ := ComplexPoint Z[X.over,I]
    let Ft := ComplexPoint Bl[X.over,I]
    let L0 := masterOrdinaryCoordinateSubgroup
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup X.over.left ⧸
        (⨅ L : InvertibleSheaf X.over.left,
          (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing X.over.hom L).ker))
    let xSub (j : ℤ) : L0 := ⟨(0, ![j, 0, 0]), rfl⟩
    let ySub (j : ℤ) : L0 := ⟨(0, ![0, j, 0]), rfl⟩
    let factorX (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology FX ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).1.choose_spec.unit
    let factorZNeg (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology FZ ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit
    let factorZPos (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology FZ ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.1.choose_spec.unit
    let factorXt (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology Ft ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.2.choose_spec.unit
    let multX (j : ℤ) : LocalizedBorelLoopCohomology FX ℂ :=
      (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FX ℂ)) factorX j).1.1
    let multZ (j : ℤ) : LocalizedBorelLoopCohomology FZ ℂ :=
      (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FZ ℂ)) factorZNeg j *
       iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FZ ℂ)) factorZPos (-j)).1.1
    let multXt (j : ℤ) : LocalizedBorelLoopCohomology Ft ℂ :=
      (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology Ft ℂ)) factorXt (-j)).1.1
    let restriction := masterBorelRestrictionHom X.over I g
    ∀ (d : ℕ) (p : D → M → ((Fin N × ℕ) →₀ Polynomial ℂ))
        (R : M → localizedRationalGiventalSpace X.over I r hr codimension g ampleW),
        MasterFourierHomogeneousInput X I r hr codimension g ampleW N frame.basis frame.degree d p R →
        ∀ j : ℕ, ∃ (p_j : D → M → ((Fin N × ℕ) →₀ Polynomial ℂ))
          (R_j : M → localizedRationalGiventalSpace X.over I r hr codimension g ampleW),
          MasterFourierHomogeneousInput X I r hr codimension g ampleW N frame.basis frame.degree
            ((d : ℤ) + 2 * (j : ℤ)) p_j R_j ∧
          ∀ ℓ : L0,
            (restriction ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ampleW (R_j 0)).coeff ℓ)).1 =
              multX (j : ℤ) * localizedBorelTranslate FX (fun _ _ => rfl) (j : ℤ)
                (restriction ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ampleW (R 0)).coeff (ℓ - xSub (j : ℤ)))).1 ∧
            (restriction ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ampleW (R_j 0)).coeff ℓ)).2.1 =
              multZ (j : ℤ) * localizedBorelTranslate FZ (fun _ _ => rfl) (j : ℤ)
                (restriction ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ampleW (R 0)).coeff (ℓ - ySub (j : ℤ)))).2.1 ∧
            (restriction ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ampleW (R_j 0)).coeff ℓ)).2.2 =
              multXt (j : ℤ) * localizedBorelTranslate Ft (fun _ _ => rfl) (j : ℤ)
                (restriction ((intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ampleW (R 0)).coeff ℓ)).2.2 := by
  intro lat D J M FX FZ Ft L0 xSub ySub factorX factorZNeg factorZPos factorXt multX multZ multXt
    restriction d p R hR j
  obtain ⟨p_j, R_j, hR_j, hRes⟩ :=
    iritaniColumns_shift_iter_bulk X I r hr codimension g ampleW h frame P d p R hR j
  exact ⟨p_j, R_j, hR_j, hRes 0⟩

end HodgeAtoms
