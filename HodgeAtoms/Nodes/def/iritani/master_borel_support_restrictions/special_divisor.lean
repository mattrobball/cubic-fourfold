module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
public import Hironaka.Scheme.Snc.SmoothDivisor
import HodgeAtoms.Nodes.«def».iritani.master_blowup.centre_def.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.blowup_bridge
import Hironaka.Resolution.Algebraic.Snc.SncInvertible
import Hironaka.Resolution.Algebraic.MaximalContact.Transform
import Hironaka.Resolution.Algebraic.MaximalContact.AgreeOnBlowUp
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "Wbl[" X "," I "]" => Over.mk ((C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩

/-- A closed immersion of a smooth variety of dimension `n` into a smooth variety of dimension
`n + 1` has a smooth divisor as image, and its ideal is effective Cartier. -/
theorem isSmoothDivisor_ker_of_smoothOfRelativeDimension {A B : Scheme.{0}} (b : B ⟶ S)
    (n : ℕ) [SmoothOfRelativeDimension (n + 1) b] (i : A ⟶ B) [IsClosedImmersion i]
    [SmoothOfRelativeDimension n (i ≫ b)] :
    IsSmoothDivisor i.ker ∧ i.ker.IsEffectiveCartier := by
  have hker : i.ker.subschemeι.ker = i.ker := i.ker.ker_subschemeι
  have : IsIso (IsClosedImmersion.lift i.ker.subschemeι i hker.le) :=
    IsClosedImmersion.isIso_lift _ _ hker
  have hloc : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} n) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance
  have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension n) := hloc.toRespects
  have hcomp : IsClosedImmersion.lift i.ker.subschemeι i hker.le ≫ (i.ker.subschemeι ≫ b) =
      i ≫ b := by
    rw [← Category.assoc, IsClosedImmersion.lift_fac]
  have hsm : SmoothOfRelativeDimension n (i.ker.subschemeι ≫ b) := by
    refine (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension n)
      (IsClosedImmersion.lift i.ker.subschemeι i hker.le) (i.ker.subschemeι ≫ b)).1 ?_
    rw [hcomp]
    infer_instance
  have : SmoothOfRelativeDimension ((n + 1) - 1) (i.ker.subschemeι ≫ b) := hsm
  have hD : IsSmoothDivisor i.ker :=
    isSmoothDivisor_of_smoothOfRelativeDimension (k := ℂ) b (n + 1) (by omega) i.ker
  have : Smooth b := SmoothOfRelativeDimension.smooth (n + 1) b
  exact ⟨hD, (isEffectiveCartier_iff_isInvertible _).2
    (Hironaka.Snc.isInvertible_of_isSmoothDivisor (k := ℂ) b hD)⟩

/-- On the blowup of `X × ℙ¹` along `Z × 0`, the pullback of the divisor `X × 0` is the sum of
the exceptional divisor and the strict transform, and the class of the strict transform
restricted to `X̃` is the inverse of the class of the exceptional ideal of `X̃`. -/
theorem masterSpecial_lineBundleClass_pullback
    (X : Over S) [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [Smooth (I.subschemeι ≫ X.hom)] (g : G[X,I]) (m : ℕ)
    [SmoothOfRelativeDimension m X.hom]
    [SmoothOfRelativeDimension m (I.blowUpπ ≫ X.hom)]
    [SmoothOfRelativeDimension (m + 1) Wbl[X,I].hom] :
    let j : Bl[X,I] ⟶ Wbl[X,I] := g.special ≫ (masterBlowupIso X I).hom
    ∃ hD : (j.left.ker).IsEffectiveCartier,
      LineBundleClass.pullback j.left (LineBundleClass.mk hD.toInvertibleSheaf) =
        (LineBundleClass.mk g.ordinaryCartier.toInvertibleSheaf)⁻¹ := by
  intro j
  let ε : 𝟙_ (Over S) ⟶ Pline := scalingActionEndpoint (B := S) (0 : Fin 2)
  let sl : X ⟶ X ⊗ Pline := lift (𝟙 X) (toUnit X ≫ ε)
  let H : (X ⊗ Pline).left.IdealSheafData := sl.left.ker
  let π := (C[X,I]).blowUpπ
  let Dst : (C[X,I]).blowUp.IdealSheafData := H.strictTransform C[X,I]
  -- the special component is the strict transform of `X × 0`
  have hj0 : j.left = g.special.left ≫ eqToHom (masterBlowup_left X I) := by
    show (g.special ≫ (masterBlowupIso X I).hom).left = _
    rw [Over.comp_left, masterBlowupIso_hom_left]
  have hj1 : j.left = g.strictTransform.hom ≫ Dst.subschemeι := hj0.trans g.special_eq
  have : IsClosedImmersion j.left := by
    rw [hj1]
    infer_instance
  have hjker : j.left.ker = Dst := by
    rw [hj1, Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_subschemeι]
  have : SmoothOfRelativeDimension m (j.left ≫ Wbl[X,I].hom) := by
    have h : j.left ≫ Wbl[X,I].hom = I.blowUpπ ≫ X.hom := Over.w j
    rw [h]
    infer_instance
  have hD : (j.left.ker).IsEffectiveCartier :=
    (isSmoothDivisor_ker_of_smoothOfRelativeDimension Wbl[X,I].hom m j.left).2
  refine ⟨hD, ?_⟩
  -- the product `X × ℙ¹` and the divisor `X × 0`
  have : SmoothOfRelativeDimension 1 (ProjectiveSpace.toBase (Fin 2) S) :=
    projective_space_smooth_relative_dimension 1
  have : IsProper X.hom := inferInstance
  have : SmoothOfRelativeDimension 1 (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S)) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
      (IsPullback.of_hasPullback X.hom (ProjectiveSpace.toBase (Fin 2) S)).flip inferInstance
  have : SmoothOfRelativeDimension (m + 1) (X ⊗ Pline).hom := by
    change SmoothOfRelativeDimension (m + 1)
      (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S) ≫ X.hom)
    rw [Nat.add_comm]
    exact smoothOfRelativeDimension_comp (n := 1) (m := m) _ _
  have hslfst : sl.left ≫ (fst X Pline).left = 𝟙 X.left := by
    rw [← Over.comp_left, lift_fst]
    rfl
  have hslsnd : sl.left ≫ (snd X Pline).left = X.hom ≫ ε.left := by
    rw [← Over.comp_left, lift_snd, Over.comp_left]
    rfl
  have : IsClosedImmersion sl.left := by
    have : IsSeparated (ProjectiveSpace.toBase (Fin 2) S) := inferInstance
    have : IsSeparated (fst X Pline).left :=
      inferInstanceAs (IsSeparated (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S)))
    have : IsClosedImmersion (sl.left ≫ (fst X Pline).left) := by
      rw [hslfst]
      infer_instance
    exact IsClosedImmersion.of_comp sl.left (fst X Pline).left
  have : SmoothOfRelativeDimension m (sl.left ≫ (X ⊗ Pline).hom) := by
    have h : sl.left ≫ (X ⊗ Pline).hom = X.hom := Over.w sl
    rw [h]
    infer_instance
  have hH := isSmoothDivisor_ker_of_smoothOfRelativeDimension (X ⊗ Pline).hom m sl.left
  -- the centre lies in `X × 0`
  have hHC : H ≤ C[X,I] := by
    let i : Over.mk (I.subschemeι ≫ X.hom) ⟶ X := Over.homMk I.subschemeι rfl
    have h : i ⊗ₘ ε = (ρ_ _).hom ≫ i ≫ sl := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [tensorHom_fst, Category.assoc, Category.assoc, lift_fst, Category.comp_id,
          rightUnitor_hom]
      · rw [tensorHom_snd, Category.assoc, Category.assoc, lift_snd, ← Category.assoc i,
          ← Category.assoc, toUnit_unique ((ρ_ _).hom ≫ i ≫ toUnit X) (snd _ _)]
    have h' : (i ⊗ₘ ε).left = (((ρ_ _).hom ≫ i).left) ≫ sl.left := by
      rw [h, ← Over.comp_left, Category.assoc]
    rw [masterBlowupCentre_def]
    change H ≤ (i ⊗ₘ ε).left.ker
    rw [h']
    exact Scheme.Hom.le_ker_comp _ _
  have hCsm : Smooth ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom) := by
    have h : (C[X,I]).subschemeι ≫ (X ⊗ Pline).hom =
        g.centerIso.hom ≫ (I.subschemeι ≫ X.hom) := by
      rw [← g.centerIso_over, Category.assoc, Category.assoc]
      exact congrArg (fun f => g.centerIso.hom ≫ I.subschemeι ≫ f) (Over.w sl)
    rw [h]
    infer_instance
  have hmul : (C[X,I]).exceptionalDivisor * Dst = H.comap π := by
    have h1 : Dst = H.markedTransform C[X,I] 1 :=
      Scheme.IdealSheafData.strictTransform_eq_markedTransform_one (k := ℂ) (X ⊗ Pline).hom
        (m + 1) C[X,I] hCsm H hH.1 hHC
    rw [h1]
    exact Scheme.IdealSheafData.exceptionalDivisor_mul_markedTransform_one hHC
  -- the divisor `0` on the line
  have : IsClosedImmersion ε.left := by
    have : IsClosedImmersion (ε.left ≫ ProjectiveSpace.toBase (Fin 2) S) := by
      have h : ε.left ≫ ProjectiveSpace.toBase (Fin 2) S = 𝟙 (𝟙_ (Over S)).left := Over.w ε
      rw [h]
      infer_instance
    have : IsSeparated (ProjectiveSpace.toBase (Fin 2) S) := inferInstance
    exact IsClosedImmersion.of_comp ε.left (ProjectiveSpace.toBase (Fin 2) S)
  have : SmoothOfRelativeDimension 0 (ε.left ≫ ProjectiveSpace.toBase (Fin 2) S) := by
    have h : ε.left ≫ ProjectiveSpace.toBase (Fin 2) S = 𝟙 (𝟙_ (Over S)).left := Over.w ε
    rw [h]
    infer_instance
  have hI0 : (ε.left.ker).IsEffectiveCartier :=
    (isSmoothDivisor_ker_of_smoothOfRelativeDimension
      (ProjectiveSpace.toBase (Fin 2) S) 0 ε.left).2
  have hsq : IsPullback sl.left X.hom (snd X Pline).left ε.left := by
    have hr : IsPullback (fst X Pline).left (snd X Pline).left X.hom
        (ProjectiveSpace.toBase (Fin 2) S) :=
      IsPullback.of_hasPullback X.hom (ProjectiveSpace.toBase (Fin 2) S)
    have hε : ε.left ≫ ProjectiveSpace.toBase (Fin 2) S = 𝟙 S := Over.w ε
    have ho : IsPullback (sl.left ≫ (fst X Pline).left) X.hom X.hom
        (ε.left ≫ ProjectiveSpace.toBase (Fin 2) S) := by
      rw [hslfst, hε]
      exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
    exact IsPullback.of_right ho hslsnd hr
  have hHI0 : H = (ε.left.ker).comap (snd X Pline).left :=
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback ε.left hsq
  -- the class computation
  have mk_congr : ∀ (A B : (C[X,I]).blowUp.IdealSheafData) (hA : A.IsEffectiveCartier)
      (hB : B.IsEffectiveCartier), A = B →
      LineBundleClass.mk hA.toInvertibleSheaf = LineBundleClass.mk hB.toInvertibleSheaf := by
    intro A B hA hB h
    subst h
    rfl
  have hEc : (C[X,I]).exceptionalDivisor.IsEffectiveCartier := g.deformationCartier
  have hDst : Dst.IsEffectiveCartier := hjker ▸ hD
  have hprod := TauCeti.isEffectiveCartier_mul hEc hDst
  have hHπ : (H.comap π).IsEffectiveCartier := hmul ▸ hprod
  have hED : ((C[X,I]).exceptionalDivisor.comap j.left).IsEffectiveCartier := by
    rw [hj0, g.special_exceptional]
    exact g.ordinaryCartier
  have hE1 : LineBundleClass.pullback j.left (LineBundleClass.mk hEc.toInvertibleSheaf) =
      LineBundleClass.mk g.ordinaryCartier.toInvertibleSheaf := by
    refine (hEc.pullback_mk_toInvertibleSheaf hED).trans ?_
    have key : ∀ (A : I.blowUp.IdealSheafData) (hA : A.IsEffectiveCartier),
        A = I.exceptionalDivisor → LineBundleClass.mk hA.toInvertibleSheaf =
          LineBundleClass.mk g.ordinaryCartier.toInvertibleSheaf := by
      intro A hA h
      subst h
      rfl
    exact key _ hED (by rw [hj0]; exact g.special_exceptional)
  have hπH : LineBundleClass.pullback π (LineBundleClass.mk hH.2.toInvertibleSheaf) =
      LineBundleClass.mk hHπ.toInvertibleSheaf :=
    hH.2.pullback_mk_toInvertibleSheaf hHπ
  have hjπ : j.left ≫ π = I.blowUpπ ≫ sl.left := by
    have h : j ≫ (Over.homMk π rfl : Wbl[X,I] ⟶ X ⊗ Pline) =
        (Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X) ≫ sl := by
      show (g.special ≫ (masterBlowupIso X I).hom) ≫ _ = _
      rw [Category.assoc, masterBlowupIso_hom_comp_blowdown]
      exact g.special_over
    exact congrArg CommaMorphism.left h
  have hsl : LineBundleClass.pullback sl.left (LineBundleClass.mk hH.2.toInvertibleSheaf) = 1 := by
    have hH' : ((ε.left.ker).comap (snd X Pline).left).IsEffectiveCartier := hHI0 ▸ hH.2
    have h1 : LineBundleClass.mk hH.2.toInvertibleSheaf =
        LineBundleClass.pullback (snd X Pline).left
          (LineBundleClass.mk hI0.toInvertibleSheaf) := by
      rw [hI0.pullback_mk_toInvertibleSheaf hH']
      have key : ∀ (A B : (X ⊗ Pline).left.IdealSheafData) (hA : A.IsEffectiveCartier)
          (hB : B.IsEffectiveCartier), A = B →
          LineBundleClass.mk hA.toInvertibleSheaf = LineBundleClass.mk hB.toInvertibleSheaf := by
        intro A B hA hB h
        subst h
        rfl
      exact key _ _ _ _ hHI0
    have h0 : LineBundleClass.pullback ε.left (LineBundleClass.mk hI0.toInvertibleSheaf) = 1 :=
      Subsingleton.elim (α := LineBundleClass (Spec (CommRingCat.of ℂ))) _ _
    rw [h1, LineBundleClass.pullback_comp, hslsnd, ← LineBundleClass.pullback_comp, h0,
      LineBundleClass.pullback_one]
  have htot : LineBundleClass.pullback j.left (LineBundleClass.mk hHπ.toInvertibleSheaf) = 1 := by
    rw [← hπH, LineBundleClass.pullback_comp, hjπ, ← LineBundleClass.pullback_comp, hsl,
      LineBundleClass.pullback_one]
  have hsplit : (LineBundleClass.mk hHπ.toInvertibleSheaf : LineBundleClass Wbl[X,I].left) =
      (LineBundleClass.mk hEc.toInvertibleSheaf : LineBundleClass Wbl[X,I].left) *
        LineBundleClass.mk hD.toInvertibleSheaf := by
    refine (mk_congr _ _ hHπ hprod hmul.symm).trans
      ((LineBundleClass.mk_toInvertibleSheaf_mul hEc hDst).trans ?_)
    exact congrArg (_ * ·) (mk_congr _ _ hDst hD hjker.symm)
  have hfin := (congrArg (LineBundleClass.pullback j.left) hsplit).symm.trans htot
  rw [LineBundleClass.pullback_mul, hE1] at hfin
  exact eq_inv_of_mul_eq_one_right hfin

end HodgeAtoms
