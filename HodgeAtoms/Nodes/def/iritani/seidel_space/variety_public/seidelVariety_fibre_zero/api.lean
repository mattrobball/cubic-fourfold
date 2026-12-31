module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_quotient
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_dim_eq.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild4
public import HodgeAtoms.Nodes.def.iritani.master_effective_degree.product_tangent
public import HodgeAtoms.Nodes.Concepts.scheme_differential_cotangent_map
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
import HodgeAtoms.Nodes.def.iritani.master_effective_degree.product_tangent.pullback_iso
import HodgeAtoms.Nodes.Concepts.scheme_differential_cotangent_map_isIso
import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import Hironaka.Resolution.Algebraic.Kol07.Thm36.RelativeDimensionConstancy
import Hironaka.Scheme.BlowUp.ExceptionalSetSmooth
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FiniteTypeLocalAtSource
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Noetherian

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits
  MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AlgebraicGeometry Polynomial
open HodgeAtoms.SeidelVarietyHelpers

namespace HodgeAtoms.SeidelVarietyHelpers

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "A1Over" => Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])))

/-- The vector `(1, a)` in `ℂ²`. -/
def zeroChartVec (a : ℂ) : SeidelVector :=
  ⟨![1, a], by
    intro h
    have h0 : (1 : ℂ) = 0 := by simpa using congrFun h 0
    exact one_ne_zero h0⟩

/-- The vector `(1, 0)` is `zeroChartVec 0`. -/
theorem zeroChartVec_zero : zeroChartVec 0 = seidelZeroVector := by
  have hfun : (zeroChartVec 0).val = (seidelZeroVector).val := by
    funext i
    fin_cases i
    · change (zeroChartVec 0).val 0 = seidelZeroVector.val 0
      rw [seidelZeroVector_val_zero]
      rfl
    · change (zeroChartVec 0).val 1 = seidelZeroVector.val 1
      rw [seidelZeroVector_val_one]
      rfl
  exact Subtype.ext hfun

/-- A point of the zero chart written through the inverse chart isomorphism maps under the
quotient to the Seidel class of `(1, a)` and its `Y`-coordinate. -/
theorem map_chartZero_inv_quotient {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y)
    (e0 : openScheme (puncturedPlane ⊗ Y.over)
        ((puncturedPlane ⊗ Y.over).left.basicOpen (chartFun Y 0)) ≅
      (T₁).X ⊗ (A1Over ⊗ Y.over))
    (he0 : ∀ w : 𝟙_ (Over Sℂ) ⟶
        openScheme (puncturedPlane ⊗ Y.over)
          ((puncturedPlane ⊗ Y.over).left.basicOpen (chartFun Y 0)),
      ∃ s : ℂˣ, (s : ℂ) = ptEval (w ≫ openInclusion _ _) (chartFun Y 0) ∧
        w ≫ e0.hom = lift ((torusPt (ULift.{0} (Fin 1))).symm fun _ => s)
          (lift (a1Pt (ptEval (w ≫ openInclusion _ _) (chartFun Y 1) * (s⁻¹ : ℂˣ)))
            (s ^ (-k) • (w ≫ openInclusion _ _ ≫ snd _ _ : ComplexPoint Y.over))))
    (p : 𝟙_ (Over Sℂ) ⟶ (T₁).X ⊗ (A1Over ⊗ Y.over)) :
    p ≫ e0.inv ≫ openInclusion _ _ ≫ E.quotient =
      E.points (seidelMk k (zeroChartVec (a1Coord (p ≫ snd (T₁).X (A1Over ⊗ Y.over) ≫
        fst A1Over Y.over)))
        (p ≫ snd (T₁).X (A1Over ⊗ Y.over) ≫ snd A1Over Y.over)) := by
  let Q : Over Sℂ := puncturedPlane ⊗ Y.over
  let Z : Over Sℂ := A1Over ⊗ Y.over
  let U : Q.left.Opens := Q.left.basicOpen (chartFun Y 0)
  let inc : openScheme Q U ⟶ Q := openInclusion Q U
  let w : 𝟙_ (Over Sℂ) ⟶ openScheme Q U := p ≫ e0.inv
  let yp : ComplexPoint Y.over := p ≫ snd (T₁).X Z ≫ snd A1Over Y.over
  let yq : ComplexPoint Y.over := (w ≫ inc) ≫ snd puncturedPlane Y.over
  obtain ⟨s, hs, hw⟩ := he0 w
  have hw' : p = w ≫ e0.hom := by
    change p = (p ≫ e0.inv) ≫ e0.hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- The coordinate of the pulled-back point on the affine line.
  have ha : a1Coord (p ≫ snd (T₁).X Z ≫ fst A1Over Y.over) =
      ptEval (w ≫ inc) (chartFun Y 1) * (s⁻¹ : ℂˣ) := by
    rw [hw']
    have hcomp : (w ≫ e0.hom) ≫ snd (T₁).X Z ≫ fst A1Over Y.over =
        a1Pt (ptEval (w ≫ inc) (chartFun Y 1) * (s⁻¹ : ℂˣ)) := by
      rw [hw]
      change (lift ((torusPt (ULift.{0} (Fin 1))).symm fun _ => s)
          (lift (a1Pt (ptEval (w ≫ inc) (chartFun Y 1) * (s⁻¹ : ℂˣ)))
            (s ^ (-k) • yq)) ≫
          snd (T₁).X Z ≫ fst A1Over Y.over) = _
      rw [lift_snd_assoc, lift_fst]
    rw [hcomp, a1Coord_a1Pt]
  -- The `Y`-coordinate of the pulled-back point.
  have hy : yq = (s ^ k : ℂˣ) • yp := by
    have hcomp : (w ≫ e0.hom) ≫ snd (T₁).X Z ≫ snd A1Over Y.over =
        s ^ (-k) • yq := by
      rw [hw]
      change (lift ((torusPt (ULift.{0} (Fin 1))).symm fun _ => s)
          (lift (a1Pt (ptEval (w ≫ inc) (chartFun Y 1) * (s⁻¹ : ℂˣ)))
            (s ^ (-k) • yq)) ≫
          snd (T₁).X Z ≫ snd A1Over Y.over) = _
      rw [lift_snd_assoc, lift_snd]
    have hp : yp = s ^ (-k) • yq := by
      change p ≫ snd (T₁).X Z ≫ snd A1Over Y.over =
        s ^ (-k) • yq
      rw [show p ≫ snd (T₁).X Z ≫ snd A1Over Y.over =
        (w ≫ e0.hom) ≫ snd (T₁).X Z ≫ snd A1Over Y.over from by rw [hw']]
      exact hcomp
    calc yq = (1 : ℂˣ) • yq := (one_smul _ _).symm
      _ = ((s ^ k : ℂˣ) * s ^ (-k)) • yq := by
          rw [← zpow_add, add_neg_cancel, zpow_zero]
      _ = (s ^ k : ℂˣ) • (s ^ (-k) • yq) := by
          rw [mul_smul]
      _ = (s ^ k : ℂˣ) • yp := by rw [← hp]
  -- The coordinates of the punctured-plane point.
  let u : ComplexPoint puncturedPlane := (w ≫ inc) ≫ fst puncturedPlane Y.over
  have hcoord : ∀ i : Fin 2, (s • zeroChartVec (a1Coord
      (p ≫ snd (T₁).X Z ≫ fst A1Over Y.over))).val i = puncturedPlaneCoordinate u i := by
    intro i
    rw [ptEval_coordP]
    have hchart : ptEval u (coordP i) = ptEval (w ≫ inc) (chartFun Y i) := by
      have := ptEval_chartFun (Y := Y) (w ≫ inc) i
      exact this.symm
    rw [hchart]
    fin_cases i
    · rw [seidelVector_smul_val]
      change (s : ℂ) * 1 = ptEval (w ≫ inc) (chartFun Y 0)
      rw [mul_one, hs]
    · rw [seidelVector_smul_val]
      change (s : ℂ) * (a1Coord (p ≫ snd (T₁).X Z ≫ fst A1Over Y.over)) =
        ptEval (w ≫ inc) (chartFun Y 1)
      rw [ha]
      have hinv : (s : ℂ) * ((s⁻¹ : ℂˣ) : ℂ) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc (s : ℂ) * (ptEval (w ≫ inc) (chartFun Y 1) * ((s⁻¹ : ℂˣ) : ℂ))
          = ptEval (w ≫ inc) (chartFun Y 1) * ((s : ℂ) * ((s⁻¹ : ℂˣ) : ℂ)) := by ring
        _ = ptEval (w ≫ inc) (chartFun Y 1) := by rw [hinv, mul_one]
  have hlift : lift u yq = w ≫ inc := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst]
    · rw [lift_snd]
  have hq := E.quotient_points u yq (s • zeroChartVec (a1Coord
    (p ≫ snd (T₁).X Z ≫ fst A1Over Y.over))) hcoord
  calc p ≫ e0.inv ≫ openInclusion Q U ≫ E.quotient
      = (w ≫ inc) ≫ E.quotient := by rfl
    _ = (lift u yq) ≫ E.quotient := by rw [hlift]
    _ = E.points (seidelMk k (s • zeroChartVec (a1Coord
          (p ≫ snd (T₁).X Z ≫ fst A1Over Y.over))) yq) := hq
    _ = E.points (seidelMk k (s • zeroChartVec (a1Coord
          (p ≫ snd (T₁).X Z ≫ fst A1Over Y.over)))
          ((s ^ k : ℂˣ) • yp)) := by rw [hy]
    _ = E.points (seidelMk k (zeroChartVec (a1Coord
          (p ≫ snd (T₁).X Z ≫ fst A1Over Y.over))) yp) := by
        rw [seidelMk_smul]

/-- The chart section `𝔸¹ × Y ⟶ E` over the zero chart of the Seidel variety. -/
noncomputable def chartZeroSection {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y)
    (e0 : openScheme (puncturedPlane ⊗ Y.over)
        ((puncturedPlane ⊗ Y.over).left.basicOpen (chartFun Y 0)) ≅
      (T₁).X ⊗ (A1Over ⊗ Y.over)) :
    A1Over ⊗ Y.over ⟶ E.variety.over :=
  lift (toUnit (A1Over ⊗ Y.over) ≫ η[(T₁).X]) (𝟙 (A1Over ⊗ Y.over)) ≫
    e0.inv ≫ openInclusion (puncturedPlane ⊗ Y.over)
      ((puncturedPlane ⊗ Y.over).left.basicOpen (chartFun Y 0)) ≫ E.quotient

/-- On a complex point, the chart section evaluates to the corresponding Seidel class. -/
theorem map_chartZeroSection {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y)
    (e0 : openScheme (puncturedPlane ⊗ Y.over)
        ((puncturedPlane ⊗ Y.over).left.basicOpen (chartFun Y 0)) ≅
      (T₁).X ⊗ (A1Over ⊗ Y.over))
    (he0 : ∀ w : 𝟙_ (Over Sℂ) ⟶
        openScheme (puncturedPlane ⊗ Y.over)
          ((puncturedPlane ⊗ Y.over).left.basicOpen (chartFun Y 0)),
      ∃ s : ℂˣ, (s : ℂ) = ptEval (w ≫ openInclusion _ _) (chartFun Y 0) ∧
        w ≫ e0.hom = lift ((torusPt (ULift.{0} (Fin 1))).symm fun _ => s)
          (lift (a1Pt (ptEval (w ≫ openInclusion _ _) (chartFun Y 1) * (s⁻¹ : ℂˣ)))
            (s ^ (-k) • (w ≫ openInclusion _ _ ≫ snd _ _ : ComplexPoint Y.over))))
    (z : 𝟙_ (Over Sℂ) ⟶ A1Over ⊗ Y.over) :
    z ≫ chartZeroSection E e0 =
      E.points (seidelMk k (zeroChartVec (a1Coord (z ≫ fst A1Over Y.over)))
        (z ≫ snd A1Over Y.over)) := by
  let Z : Over Sℂ := A1Over ⊗ Y.over
  let p : 𝟙_ (Over Sℂ) ⟶ (T₁).X ⊗ Z :=
    z ≫ lift (toUnit Z ≫ η[(T₁).X]) (𝟙 Z)
  have hpsnd : p ≫ snd (T₁).X Z = z := by
    change z ≫ lift (toUnit Z ≫ η[(T₁).X]) (𝟙 Z) ≫ snd (T₁).X Z = z
    rw [lift_snd, Category.comp_id]
  have h := map_chartZero_inv_quotient (k := k) E e0 he0 p
  have h' : p ≫ e0.inv ≫ openInclusion _ _ ≫ E.quotient =
      z ≫ chartZeroSection E e0 := by
    rfl
  rw [← h']
  rw [h]
  have hfst : p ≫ snd (T₁).X Z ≫ fst A1Over Y.over = z ≫ fst A1Over Y.over := by
    change (p ≫ snd (T₁).X Z) ≫ fst A1Over Y.over = z ≫ fst A1Over Y.over
    rw [hpsnd]
  have hsnd' : p ≫ snd (T₁).X Z ≫ snd A1Over Y.over = z ≫ snd A1Over Y.over := by
    change (p ≫ snd (T₁).X Z) ≫ snd A1Over Y.over = z ≫ snd A1Over Y.over
    rw [hpsnd]
  rw [hfst, hsnd']

/-- The zero fibre gives a section `Y ⟶ E` of the Seidel variety. -/
noncomputable def fibreZeroSection {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y)
    (e0 : openScheme (puncturedPlane ⊗ Y.over)
        ((puncturedPlane ⊗ Y.over).left.basicOpen (chartFun Y 0)) ≅
      (T₁).X ⊗ (A1Over ⊗ Y.over)) :
    Y.over ⟶ E.variety.over :=
  lift (toUnit Y.over ≫ a1Pt 0) (𝟙 Y.over) ≫ chartZeroSection E e0

/-- On complex points, the zero-fibre section is the zero-fibre inclusion of the Seidel
space. -/
theorem map_fibreZeroSection {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y)
    (e0 : openScheme (puncturedPlane ⊗ Y.over)
        ((puncturedPlane ⊗ Y.over).left.basicOpen (chartFun Y 0)) ≅
      (T₁).X ⊗ (A1Over ⊗ Y.over))
    (he0 : ∀ w : 𝟙_ (Over Sℂ) ⟶
        openScheme (puncturedPlane ⊗ Y.over)
          ((puncturedPlane ⊗ Y.over).left.basicOpen (chartFun Y 0)),
      ∃ s : ℂˣ, (s : ℂ) = ptEval (w ≫ openInclusion _ _) (chartFun Y 0) ∧
        w ≫ e0.hom = lift ((torusPt (ULift.{0} (Fin 1))).symm fun _ => s)
          (lift (a1Pt (ptEval (w ≫ openInclusion _ _) (chartFun Y 1) * (s⁻¹ : ℂˣ)))
            (s ^ (-k) • (w ≫ openInclusion _ _ ≫ snd _ _ : ComplexPoint Y.over))))
    (y : ComplexPoint Y.over) :
    Point.map (fibreZeroSection E e0) y =
      E.points (seidelFibreZero k (ComplexPoint Y.over) y) := by
  let z : 𝟙_ (Over Sℂ) ⟶ A1Over ⊗ Y.over :=
    y ≫ lift (toUnit Y.over ≫ a1Pt 0) (𝟙 Y.over)
  have hzs : z ≫ snd A1Over Y.over = y := by
    change y ≫ lift (toUnit Y.over ≫ a1Pt 0) (𝟙 Y.over) ≫ snd A1Over Y.over = y
    rw [lift_snd, Category.comp_id]
  have hyunit : y ≫ toUnit Y.over = 𝟙 (𝟙_ (Over Sℂ)) := by
    simpa using (SemiCartesianMonoidalCategory.toUnit_unique (y ≫ toUnit Y.over)
      (𝟙 (𝟙_ (Over Sℂ))))
  have hzf : z ≫ fst A1Over Y.over = a1Pt 0 := by
    change y ≫ lift (toUnit Y.over ≫ a1Pt 0) (𝟙 Y.over) ≫ fst A1Over Y.over = a1Pt 0
    rw [lift_fst]
    change (y ≫ toUnit Y.over) ≫ a1Pt 0 = a1Pt 0
    rw [hyunit]
    rfl
  have h := map_chartZeroSection E e0 he0 z
  change y ≫ fibreZeroSection E e0 = _
  rw [show y ≫ fibreZeroSection E e0 = z ≫ chartZeroSection E e0 from rfl]
  rw [h]
  have hcoord : a1Coord (z ≫ fst A1Over Y.over) = 0 := by
    rw [hzf, a1Coord_a1Pt]
  rw [hcoord, hzs, zeroChartVec_zero]
  rw [← seidelFibreZero_apply]

/-- The quotient morphism from the zero chart equals the second projection followed by the chart
section. -/
theorem chartZero_quotient_eq {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y)
    (e0 : openScheme (puncturedPlane ⊗ Y.over)
        ((puncturedPlane ⊗ Y.over).left.basicOpen (chartFun Y 0)) ≅
      (T₁).X ⊗ (A1Over ⊗ Y.over))
    (he0 : ∀ w : 𝟙_ (Over Sℂ) ⟶
        openScheme (puncturedPlane ⊗ Y.over)
          ((puncturedPlane ⊗ Y.over).left.basicOpen (chartFun Y 0)),
      ∃ s : ℂˣ, (s : ℂ) = ptEval (w ≫ openInclusion _ _) (chartFun Y 0) ∧
        w ≫ e0.hom = lift ((torusPt (ULift.{0} (Fin 1))).symm fun _ => s)
          (lift (a1Pt (ptEval (w ≫ openInclusion _ _) (chartFun Y 1) * (s⁻¹ : ℂˣ)))
            (s ^ (-k) • (w ≫ openInclusion _ _ ≫ snd _ _ : ComplexPoint Y.over)))) :
    e0.inv ≫ openInclusion (puncturedPlane ⊗ Y.over)
        ((puncturedPlane ⊗ Y.over).left.basicOpen (chartFun Y 0)) ≫ E.quotient =
      snd (T₁).X (A1Over ⊗ Y.over) ≫ chartZeroSection E e0 := by
  let Z : Over Sℂ := A1Over ⊗ Y.over
  haveI : Smooth (T₁).X.hom := smooth_torus_one
  haveI : Smooth (A1Over).hom := smooth_A1Over
  haveI : Smooth Y.over.hom := Y.smooth
  haveI : Smooth Z.hom := smooth_tensor_hom _ _
  haveI : Smooth ((T₁).X ⊗ Z).hom := smooth_tensor_hom _ _
  haveI : IsSeparated E.variety.over.hom :=
    @AlgebraicGeometry.IsProper.toIsSeparated _ _ _ (inferInstanceAs (IsProper E.variety.over.hom))
  haveI : LocallyOfFiniteType E.variety.over.hom := inferInstance
  refine hom_ext_points _ _ fun p => ?_
  have hL := map_chartZero_inv_quotient (k := k) E e0 he0 p
  let z : 𝟙_ (Over Sℂ) ⟶ Z := p ≫ snd (T₁).X Z
  have hR := map_chartZeroSection E e0 he0 z
  have hLhs : p ≫ e0.inv ≫ openInclusion (puncturedPlane ⊗ Y.over)
        ((puncturedPlane ⊗ Y.over).left.basicOpen (chartFun Y 0)) ≫ E.quotient =
      E.points (seidelMk k (zeroChartVec (a1Coord (z ≫ fst A1Over Y.over)))
        (z ≫ snd A1Over Y.over)) := by
    rw [hL]
    simp only [z, Z, Category.assoc]
  have hRhs : p ≫ snd (T₁).X Z ≫ chartZeroSection E e0 =
      E.points (seidelMk k (zeroChartVec (a1Coord (z ≫ fst A1Over Y.over)))
        (z ≫ snd A1Over Y.over)) := by
    change z ≫ chartZeroSection E e0 = _
    exact hR
  change p ≫ (e0.inv ≫ openInclusion (puncturedPlane ⊗ Y.over)
      ((puncturedPlane ⊗ Y.over).left.basicOpen (chartFun Y 0)) ≫ E.quotient) =
    p ≫ (snd (T₁).X Z ≫ chartZeroSection E e0)
  change p ≫ e0.inv ≫ openInclusion (puncturedPlane ⊗ Y.over)
      ((puncturedPlane ⊗ Y.over).left.basicOpen (chartFun Y 0)) ≫ E.quotient =
    p ≫ snd (T₁).X Z ≫ chartZeroSection E e0
  rw [hLhs, hRhs]


end HodgeAtoms.SeidelVarietyHelpers

end
