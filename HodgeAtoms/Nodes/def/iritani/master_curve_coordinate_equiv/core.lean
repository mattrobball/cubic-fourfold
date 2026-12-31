module

public meta import HodgeAtoms.Blueprint.Attr
import Hironaka.Scheme.IdealSheaf.Order.Constructible
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
public import Mathlib.CategoryTheory.Monoidal.Ring
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.«def».iritani.master_ordinary_curve_coord_surjective
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.master_weight_one_range
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.numerical_curve_map_generators
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.master_fibre_numerical_relations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel_torsion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective
import Mathlib.Tactic.FinCases

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology
open scoped AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials

/-- Split off the weight coordinate using the subgroup of corresponding pairs.
The two projections of that subgroup are injective by the comparison of zero relations. -/
private theorem splitMasterCurvePairs {D G N : Type*} [AddCommGroup D] [AddCommGroup G]
    [AddCommGroup N] (c : D →+ N × (Fin 3 → ℤ)) (w : G →+ ℂ)
    (R : AddSubgroup (D × G)) (hc : Function.Injective c)
    (hz : ∀ d, (c d).2 2 = 0)
    (hs : ∀ n i j, ∃ d, c d = (n, ![i, j, 0]))
    (hw : ∀ z : ℂ, (∃ β, w β = z) ↔ ∃ m : ℤ, z = (m : ℂ))
    (hd : ∀ d, ∃ β, (d, β) ∈ R)
    (hk : ∀ β, w β = 0 ↔ ∃ d, (d, β) ∈ R)
    (hr : ∀ d β, (d, β) ∈ R → (d = 0 ↔ β = 0)) :
    ∃ e : G ≃+ (N × ℤ × ℤ × ℤ),
      (∀ β, ((e β).2.2.2 : ℂ) = w β) ∧
      (∀ d β, (d, β) ∈ R → e β = ((c d).1, (c d).2 0, (c d).2 1, 0)) := by
  obtain ⟨s, hws⟩ := (hw 1).mpr ⟨1, by simp⟩
  let F : R × ℤ →+ G :=
    ((AddMonoidHom.snd D G).comp R.subtype).coprod (zmultiplesHom G s)
  have hF (p : R) (m : ℤ) : F (p, m) = p.val.2 + m • s := rfl
  have hweight (p : R) (m : ℤ) : w (F (p, m)) = (m : ℂ) := by
    have hp : w p.val.2 = 0 := (hk _).mpr ⟨p.val.1, p.property⟩
    rw [hF, map_add, hp, zero_add, map_zsmul, hws, zsmul_eq_mul, mul_one]
  have hFb : Function.Bijective F := by
    constructor
    · apply (injective_iff_map_eq_zero F).mpr
      rintro ⟨p, m⟩ h
      have hm : (m : ℂ) = 0 := (hweight p m).symm.trans ((congrArg w h).trans (map_zero w))
      have hm0 : m = 0 := by exact_mod_cast hm
      subst m
      rw [hF, zero_smul, add_zero] at h
      exact Prod.ext (Subtype.ext (Prod.ext ((hr _ _ p.property).mpr h) h)) rfl
    · intro β
      obtain ⟨m, hm⟩ := (hw (w β)).mp ⟨β, rfl⟩
      obtain ⟨d, h⟩ := (hk (β - m • s)).mp (by
        rw [map_sub, map_zsmul, hws, zsmul_eq_mul, mul_one, hm, sub_self])
      exact ⟨(⟨(d, β - m • s), h⟩, m), sub_add_cancel _ _⟩
  let K : R × ℤ →+ N × ℤ × ℤ × ℤ :=
    { toFun := fun p => ((c p.1.val.1).1, (c p.1.val.1).2 0, (c p.1.val.1).2 1, p.2)
      map_zero' := by simp
      map_add' := by intros; simp }
  have hKb : Function.Bijective K := by
    constructor
    · apply (injective_iff_map_eq_zero K).mpr
      rintro ⟨⟨⟨d, β⟩, h⟩, m⟩ he
      change ((c d).1, (c d).2 0, (c d).2 1, m) = ((0, 0, 0, 0) : N × ℤ × ℤ × ℤ) at he
      simp only [Prod.mk.injEq] at he
      obtain ⟨hn, hi, hj, hm⟩ := he
      have hd0 : d = 0 := by
        apply hc
        rw [map_zero]
        refine Prod.ext hn (funext ?_)
        intro i
        fin_cases i
        · exact hi
        · exact hj
        · exact hz d
      exact Prod.ext (Subtype.ext (Prod.ext hd0 ((hr d β h).mp hd0))) hm
    · rintro ⟨n, i, j, m⟩
      obtain ⟨d, h⟩ := hs n i j
      obtain ⟨β, hb⟩ := hd d
      refine ⟨(⟨(d, β), hb⟩, m), ?_⟩
      change ((c d).1, (c d).2 0, (c d).2 1, m) = (n, i, j, m)
      rw [h]
      rfl
  let e := (AddEquiv.ofBijective F hFb).symm.trans (AddEquiv.ofBijective K hKb)
  have he (p : R) (m : ℤ) : e (F (p, m)) = K (p, m) :=
    congrArg (AddEquiv.ofBijective K hKb) ((AddEquiv.ofBijective F hFb).symm_apply_apply (p, m))
  refine ⟨e, ?_, ?_⟩
  · intro β
    obtain ⟨⟨p, m⟩, rfl⟩ := hFb.surjective β
    rw [he, hweight]
    rfl
  · intro d β h
    have hh := he ⟨(d, β), h⟩ 0
    rw [hF, zero_smul, add_zero] at hh
    exact hh

/-- Master-space coordinates with weight-one last coordinate and the ordinary
blowup coordinates on fibre curves. -/
@[blueprint "master_curve_coordinate_equiv_core"]
theorem master_curve_coordinate_equiv_core
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let NX := oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)
    let XP1 : Over S := X ⊗ Pline
    let hpr1 : IsProper (fst X Pline).left := by
      change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S))
      infer_instance
    let hXP1 : IsProper XP1.hom := by
      rw [← Over.w (fst X Pline)]
      infer_instance
    let phiHat := C[X,I].blowUpπ
    let hphiHat : IsProper phiHat := by
      let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    let w := phiHat ≫ XP1.hom
    let hw : IsProper w := inferInstance
    let c := (blowupCurveCoordinateHomomorphism (K := ℂ) ℤ X I r hr hcodim
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).1
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    ∃ e : EquivariantNumericalCurveGroup W[X,I] ≃+ (NX × ℤ × ℤ × ℤ),
      (∀ β, ((e β).2.2.2 : ℂ) = weightOnePairing g β) ∧
      (∀ (C : Over S) [SmoothOfRelativeDimension 1 C.hom] [IsProjective C.hom]
          [ConnectedSpace C.left] [AlgebraicGeometry.IsNoetherian C.left] (f : C ⟶ W[X,I]),
        let δ := numericalCurveClassOfMap w (f.left ≫ eqToHom (masterBlowup_left X I))
        e (masterFibreCurveClass W[X,I] C f) = ((c δ).1, (c δ).2 0, (c δ).2 1, 0)) := by
  intro NX XP1 hpr1 hXP1 phiHat hphiHat w hw c
  let : ModObj (Grp.X T) W[X,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  let NW := oneCycleGroup C[X,I].blowUp ⧸
    (⨅ L : InvertibleSheaf C[X,I].blowUp, (oneCyclePairing w L).ker)
  let G := EquivariantNumericalCurveGroup W[X,I]
  let R : AddSubgroup (NW × G) := AddSubgroup.closure
    { p | ∃ (C : Over S) (_ : SmoothOfRelativeDimension 1 C.hom) (_ : IsProjective C.hom)
        (_ : ConnectedSpace C.left) (_ : AlgebraicGeometry.IsNoetherian C.left)
        (f : C ⟶ W[X,I]),
        p = (numericalCurveClassOfMap w (f.left ≫ eqToHom (masterBlowup_left X I)),
          masterFibreCurveClass W[X,I] C f) }
  let model := (⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ :
    Σ G : Grp (Over S), ModObj G.X Pline)
  have hc : Function.Injective c :=
    BlowupCoefficientRings.blowupCurveCoordinate_injective ℤ X I r hr hcodim model g
  have hz : ∀ d, (c d).2 2 = 0 := fun _ => rfl
  have hs : ∀ n i j, ∃ d, c d = (n, ![i, j, 0]) := by
    intro n i j
    obtain ⟨d, hd⟩ := masterOrdinaryCurveCoord_surjective X I r hr hcodim model g
      (n, ![i, j, 0]) rfl
    refine ⟨d, ?_⟩
    obtain ⟨hcoord, _⟩ := equivariantCurveLattice_coordinates ℝ X I r hr hcodim model g
    rw [hcoord, coordinatesAndCurveMonomials_apply ℝ X I r hr hcodim model g d] at hd
    exact hd
  have hd : ∀ d, ∃ β, (d, β) ∈ R := by
    let P := R.map (AddMonoidHom.fst NW G)
    have hP : P = ⊤ := by
      refine @numericalCurveMapGenerators (Over.mk w) hw P ?_
      intro C hconn hsm hproj hno f
      let f' := f ≫ (masterBlowupIso X I).inv
      have hleft : f'.left ≫ eqToHom (masterBlowup_left X I) = f.left := by
        dsimp only [f']
        rw [Over.comp_left, masterBlowupIso_inv_left, Category.assoc,
          eqToHom_trans, eqToHom_refl, Category.comp_id]
      refine ⟨(numericalCurveClassOfMap w (f'.left ≫ eqToHom (masterBlowup_left X I)),
        masterFibreCurveClass W[X,I] C f'), ?_, ?_⟩
      · apply AddSubgroup.subset_closure
        exact ⟨C, hsm, hproj, hconn, hno, f', rfl⟩
      · change numericalCurveClassOfMap w (f'.left ≫ eqToHom (masterBlowup_left X I)) =
          numericalCurveClassOfMap w f.left
        rw [hleft]
    intro d
    have h : d ∈ P := by rw [hP]; trivial
    obtain ⟨⟨a, β⟩, hab, ha⟩ := h
    change a = d at ha
    exact ⟨β, ha ▸ hab⟩
  have hk : ∀ β, weightOnePairing g β = 0 ↔ ∃ d, (d, β) ∈ R := by
    intro β
    constructor
    · refine QuotientAddGroup.induction_on β ?_
      intro h hh
      have hf := (masterWeightOneKernelOrdinary X I r hr hcodim g h).mp hh
      clear hh
      induction hf using AddSubgroup.closure_induction with
      | mem a ha =>
        obtain ⟨C, hsm, hp, hconn, f, heq⟩ := ha
        have hno : AlgebraicGeometry.IsNoetherian C.left := Scheme.Hom.isNoetherian_of_field C.hom
        refine ⟨numericalCurveClassOfMap w (f.left ≫ eqToHom (masterBlowup_left X I)), ?_⟩
        apply AddSubgroup.subset_closure
        refine ⟨C, hsm, hp, hconn, hno, f, Prod.ext rfl ?_⟩
        apply congrArg (QuotientAddGroup.mk (s := equivariantDivisorPairingKernel
          (ComplexPoint W[X,I]) (borelGeneratedCurveSubgroup W[X,I])))
        exact Subtype.ext heq
      | zero => exact ⟨0, R.zero_mem⟩
      | add a b _ _ ha hb =>
        obtain ⟨d, hd⟩ := ha
        obtain ⟨e, he⟩ := hb
        exact ⟨d + e, R.add_mem hd he⟩
      | neg a _ ha =>
        obtain ⟨d, hd⟩ := ha
        exact ⟨-d, R.neg_mem hd⟩
    · rintro ⟨d, hp⟩
      have hzero : ∀ p ∈ R, weightOnePairing g p.2 = 0 := by
        intro p h
        induction h using AddSubgroup.closure_induction with
        | mem a ha =>
          obtain ⟨C, hsm, hp, hconn, hno, f, rfl⟩ := ha
          apply (masterWeightOneKernelOrdinary X I r hr hcodim g _).mpr
          apply AddSubgroup.subset_closure
          exact ⟨C, hsm, hp, hconn, f, rfl⟩
        | zero => exact map_zero _
        | add a b _ _ ha hb => simp only [Prod.snd_add, map_add, ha, hb, add_zero]
        | neg a _ ha => simp only [Prod.snd_neg, map_neg, ha, neg_zero]
      exact hzero (d, β) hp
  obtain ⟨e, hwn, hpair⟩ :=
    splitMasterCurvePairs c (weightOnePairing g) R hc hz hs (masterWeightOneRange X I g) hd hk
      (masterFibreNumericalRelations X I r hr hcodim g)
  refine ⟨e, hwn, ?_⟩
  intro C hsm hp hconn hno f δ
  apply hpair
  apply AddSubgroup.subset_closure
  exact ⟨C, hsm, hp, hconn, hno, f, rfl⟩

end HodgeAtoms
