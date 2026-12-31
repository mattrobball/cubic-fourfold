module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterFixedNormalXt_normal.api
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.master_normal_data
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.specialAction
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.specialIndex
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.infinityIndex
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.special_divisor
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_charts
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_flat_iso
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- For the master degeneration of a smooth projective complex variety along a smooth integral
centre of codimension at least two, the strict transform of the zero slice has normal weight
decomposition concentrated in weight `1` with normal line `O(-D)`. -/
theorem masterFixedNormalXt_normal
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W := masterEquivariantTarget X I
    letI : ModObj (T).X W.over := g.action
    let Xt := smoothCenterBlowupVariety X I r hr hcodim
    let iXt : Xt.over ⟶ W.over := g.special
    let VXt : ({1} : Finset ℤ) → FiniteLocallyFreeSheaf Xt.scheme := fun _ =>
      (InvertibleSheaf.toFiniteLocallyFree I.blowUp).obj g.ordinaryCartier.toInvertibleSheaf
    IsNormalWeightDecomposition W Xt iXt {1} VXt := by
  let W := masterEquivariantTarget X I
  let : ModObj (T).X W.over := g.action
  let Xt := smoothCenterBlowupVariety X I r hr hcodim
  let iXt : Xt.over ⟶ W.over := g.special
  let VXt : ({1} : Finset ℤ) → FiniteLocallyFreeSheaf Xt.scheme := fun _ =>
    (InvertibleSheaf.toFiniteLocallyFree I.blowUp).obj g.ordinaryCartier.toInvertibleSheaf
  let normal := seidelMasterFixedNormalData X.over I r hr hcodim g
  let : ModObj (T).X Xt.over := ModObj.trivialAction _ _
  have hcl : IsClosedImmersion iXt.left := normal.2.2.choose
  let : IsClosedImmersion iXt.left := hcl
  have hmod : IsModHom (T).X iXt := normal.2.2.choose_spec.1
  let : IsModHom (T).X iXt := hmod
  have hC : Scheme.Modules.isFiniteLocallyFree Xt.over.left (Scheme.Hom.conormal iXt.left).obj :=
    normal.2.2.choose_spec.2
  obtain ⟨d, _, _, _, _, hXsm, hXtsm, _, hWsm, _⟩ :=
    masterBorelSupportCharts X.over I r hr hcodim g
  let : SmoothOfRelativeDimension (d + r) X.over.hom := hXsm
  let : SmoothOfRelativeDimension (d + r) (I.blowUpπ ≫ X.over.hom) := hXtsm
  let : SmoothOfRelativeDimension (d + r + 1) W.over.hom := hWsm
  have hSmXtW : SmoothOfRelativeDimension (d + r) (iXt.left ≫ W.over.hom) := by
    rw [Over.w]
    exact hXtsm
  let : SmoothOfRelativeDimension (d + r) (iXt.left ≫ W.over.hom) := hSmXtW
  have hc : iXt.left.ker.IsEffectiveCartier :=
    (isSmoothDivisor_ker_of_smoothOfRelativeDimension W.over.hom (d + r) iXt.left).2
  obtain ⟨c, f, x, hf, hx⟩ := seidelSpecial_transverseSection X.over I r hr hcodim g
  have hw :
      letI : ModObj (T).X (Over.mk Xt.over.hom) := ModObj.trivialAction _ _
      letI : ModObj (T).X (Over.mk W.over.hom) := inferInstanceAs (ModObj (T).X W.over)
      letI : IsModHom (T).X (iXt : Over.mk Xt.over.hom ⟶ Over.mk W.over.hom) := hmod
      letI : Flat (T).X.hom := by
        rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
        exact (TauCeti.moduleFlat_iff_flat_hopfSpec _ _).mp inferInstance
      (equivariantConormalPullbackIso (G := (T).X)
        (iXt : Over.mk Xt.over.hom ⟶ Over.mk W.over.hom)).inv =
        Scheme.Modules.globalSectionsSmul _
          ((fst (T).X (Over.mk Xt.over.hom)).left.appTop
            ((eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
              (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
              ((Scheme.ΓSpecIso (CommRingCat.of
                (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
                (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-1))) 1)))) := by
    let : ModObj (T).X (masterBlowup X.over I) := g.action
    let : ModObj (T).X (Over.mk (I.blowUpπ ≫ X.over.hom)) := ModObj.trivialAction _ _
    let : AlgebraicGeometry.IsIntegral (Over.mk (I.blowUpπ ≫ X.over.hom)).left := Xt.isIntegral
    let : IsClosedImmersion g.special.left := hcl
    let : IsModHom (T).X g.special := hmod
    let : Flat (T).X.hom := by
      rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
      exact (TauCeti.moduleFlat_iff_flat_hopfSpec _ _).mp inferInstance
    exact specialDivisor_inverseConormal g.special hc _ c f x hf hx
      (masterProjection_scaling X.over I g)
  let Wbl : Over S :=
    Over.mk ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom)
  let eAmb : W.over.left ⟶ Wbl.left := (masterBlowupIso X.over I).hom.left
  have hIsoAmb : IsIso eAmb :=
    ⟨(masterBlowupIso X.over I).inv.left,
      congrArg CommaMorphism.left (Iso.hom_inv_id (masterBlowupIso X.over I)),
      congrArg CommaMorphism.left (Iso.inv_hom_id (masterBlowupIso X.over I))⟩
  let : IsIso eAmb := hIsoAmb
  have hWblSm : SmoothOfRelativeDimension (d + r + 1) Wbl.hom := by
    have hloc : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} (d + r + 1)) :=
      @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance
    have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension (d + r + 1)) := hloc.toRespects
    have hcomp : (masterBlowupIso X.over I).inv.left ≫ W.over.hom = Wbl.hom :=
      Over.w (masterBlowupIso X.over I).inv
    rw [← hcomp]
    exact (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension (d + r + 1))
      (masterBlowupIso X.over I).inv.left W.over.hom).mpr hWsm
  let : SmoothOfRelativeDimension (d + r + 1) Wbl.hom := hWblSm
  obtain ⟨hD, hclass⟩ := masterSpecial_lineBundleClass_pullback X.over I g (d + r)
  let j : Xt.over ⟶ Wbl := g.special ≫ (masterBlowupIso X.over I).hom
  have hcl_j : IsClosedImmersion j.left := by
    change IsClosedImmersion (iXt.left ≫ eAmb)
    infer_instance
  let : IsClosedImmersion j.left := hcl_j
  have hclass' :
      LineBundleClass.mk ((InvertibleSheaf.pullback j.left).obj hD.toInvertibleSheaf).dual =
        LineBundleClass.mk g.ordinaryCartier.toInvertibleSheaf := by
    have h1 := congrArg Inv.inv hclass
    rw [LineBundleClass.pullback_mk, LineBundleClass.inv_mk, inv_inv] at h1
    exact h1
  obtain ⟨eLine⟩ :
      Nonempty (((InvertibleSheaf.pullback j.left).obj hD.toInvertibleSheaf).dual.obj ≅
        g.ordinaryCartier.toInvertibleSheaf.obj) :=
    LineBundleClass.mk_eq_mk_iff.mp hclass'
  have hcomm : iXt.left ≫ eAmb = 𝟙 Xt.over.left ≫ j.left := by
    rw [Category.id_comp]
    rfl
  have sq : IsPullback iXt.left (𝟙 Xt.over.left) eAmb j.left :=
    IsPullback.of_vert_isIso ⟨hcomm⟩
  have : IsIso (Stack.conormalSquareMap sq.w) := conormalSquareFlatIso sq
  let eCon : ((InvertibleSheaf.pullback j.left).obj hD.toInvertibleSheaf).obj ≅
      iXt.left.conormal.obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj j.left hD.toInvertibleSheaf) ≪≫
      (Scheme.Modules.pullback j.left).mapIso (eqToIso hD.toInvertibleSheaf_obj) ≪≫
      j.left.conormalObjIsoPullbackKer.symm ≪≫
      (Scheme.Modules.pullbackId Xt.over.left).symm.app j.left.conormal.obj ≪≫
      asIso (Stack.conormalSquareMap sq.w)
  let eDual : g.ordinaryCartier.toInvertibleSheaf.obj ≅
      (FiniteLocallyFreeSheaf.dual ⟨iXt.left.conormal.obj, hC⟩).obj :=
    eLine.symm ≪≫
      eqToIso (InvertibleSheaf.dual_obj ((InvertibleSheaf.pullback j.left).obj hD.toInvertibleSheaf)) ≪≫
      SheafOfModules.dualIso eCon ≪≫
      (eqToIso (FiniteLocallyFreeSheaf.dual_obj ⟨iXt.left.conormal.obj, hC⟩)).symm
  exact isNormalWeightDecomposition_of_scalar W Xt iXt 1 VXt hC hw ⟨eDual⟩

end HodgeAtoms
