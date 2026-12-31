module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences
import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.anticanonical_sheaf.canonical_sheaf.conormal_determinant.det_formula.ses_exterior_determinant
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.cech_level_quasi_isomorphism_public.projectiveSpaceDirectProjSmoothOfRelativeDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.projective_space_picard_public.projectiveSpaceTwistInvertible
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
import Mathlib.GroupTheory.Complement
import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

set_option linter.style.haveILetI false in
@[blueprint "conormal_determinant_formula"]
theorem conormal_determinant_formula
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ A 3)
    (hX : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let H_F := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let X : Scheme := H_F.left
    let P : Scheme := Proj A
    let i : X ⟶ P := HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
    let pP : P ⟶ Spec (CommRingCat.of ℂ) :=
      (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) A).hom
    let Ω_P : P.Modules :=
      (letI : P.Over (Spec (CommRingCat.of ℂ)) := ⟨pP⟩; P.relativeDifferentials ℂ)
    let B : X.Modules := (Scheme.Modules.pullback i).obj Ω_P
    let O_X : ℤ → X.Modules := fun k =>
      (Scheme.Modules.pullback i).obj (Proj.twistingSheaf A k)
    let Ω_X : X.Modules :=
      (letI : X.Over (Spec (CommRingCat.of ℂ)) := ⟨H_F.hom⟩; X.relativeDifferentials ℂ)
    Nonempty (TauCeti.SheafOfModules.tensorProduct X.sheaf (O_X (-3 : ℤ))
      ((SheafOfModules.exteriorPower X.sheaf 4).obj Ω_X) ≅
      (SheafOfModules.exteriorPower X.sheaf 5).obj B) := by
  intro H_F X P i pP Ω_P B O_X Ω_X
  haveI : IsClosedImmersion i := cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  haveI : SmoothOfRelativeDimension 4 H_F.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hX
  haveI : SmoothOfRelativeDimension 5 pP := by
    change SmoothOfRelativeDimension 5 (Proj.toSpecCoeff A)
    rw [Proj.toSpecCoeff_def]
    exact projectiveSpaceDirectProjSmoothOfRelativeDimension
  letI : X.Over (Spec (CommRingCat.of ℂ)) := ⟨H_F.hom⟩
  letI : P.Over (Spec (CommRingCat.of ℂ)) := ⟨pP⟩
  haveI : SmoothOfRelativeDimension 4 (X ↘ Spec (CommRingCat.of ℂ)) := by
    change SmoothOfRelativeDimension 4 H_F.hom
    infer_instance
  haveI : SmoothOfRelativeDimension 5 (P ↘ Spec (CommRingCat.of ℂ)) := by
    change SmoothOfRelativeDimension 5 pP
    infer_instance
  haveI : Smooth (X ↘ Spec (CommRingCat.of ℂ)) :=
    (inferInstance : SmoothOfRelativeDimension 4 (X ↘ Spec (CommRingCat.of ℂ))).smooth
  haveI : Smooth (P ↘ Spec (CommRingCat.of ℂ)) :=
    (inferInstance : SmoothOfRelativeDimension 5 (P ↘ Spec (CommRingCat.of ℂ))).smooth
  obtain ⟨⟨_, _, _, -, -, -, _, -, _, _⟩, e, -, hcomp, _hz, -, hz', hExact⟩ :=
    euler_and_conormal_sequences F hF hhom hX
  let pbI : X.Modules := i.conormal.obj
  let δ : pbI ⟶ B :=
    conormalToPullbackDifferentialsMap X P pP i
  let π : B ⟶ Ω_X :=
    ((letI : X.Over (Spec (CommRingCat.of ℂ)) := ⟨H_F.hom⟩;
      letI : P.Over (Spec (CommRingCat.of ℂ)) := ⟨pP⟩;
      letI : i.IsOver (Spec (CommRingCat.of ℂ)) := ⟨hcomp⟩;
      TauCeti.AlgebraicGeometry.cotangentMap ℂ i))
  let eX : O_X (-3 : ℤ) ≅ pbI :=
    (Scheme.Modules.pullback i).mapIso e ≪≫ i.conormalObjIsoPullbackKer.symm
  have hfg : (eX.hom ≫ δ) ≫ π = 0 := hz'
  have hseq : (ShortComplex.mk (eX.hom ≫ δ) π hfg).ShortExact := hExact
  haveI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible P
      (Proj.twistingSheaf A (-3 : ℤ)) :=
    projectiveSpaceTwistInvertible (-3)
  have hInv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (O_X (-3 : ℤ)) :=
    inferInstance
  let E' : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree X).obj
      ⟨O_X (-3 : ℤ), hInv⟩
  let EP : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf P :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials ℂ P
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback i).obj EP
  let EX : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials ℂ X
  have hr' : ∀ x, E'.rank x = 1 :=
    fun x => TauCeti.AlgebraicGeometry.InvertibleSheaf.rank_toFiniteLocallyFree_apply
      ⟨O_X (-3 : ℤ), hInv⟩ x
  have hrP : ∀ y, EP.rank y = 5 :=
    fun y => TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply ℂ 5 y
  have hr : ∀ x, E.rank x = 5 :=
    fun x => (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_pullback_apply i EP x).trans
      (hrP (i x))
  have hrX : ∀ x, EX.rank x = 4 :=
    fun x => TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply ℂ 4 x
  have hEobj : E.obj = B := by
    rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj]
    rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials_obj]
  have hXobj : EX.obj = Ω_X := by
    rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials_obj]
  have hE'obj : E'.obj = O_X (-3 : ℤ) := by
    rfl
  let fE : E'.obj ⟶ E.obj := eX.hom ≫ δ ≫ eqToHom hEobj.symm
  let gE : E.obj ⟶ EX.obj := eqToHom hEobj ≫ π ≫ eqToHom hXobj.symm
  have hfgE : fE ≫ gE = 0 := by
    simp only [fE, gE, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc, ← Category.assoc, hfg, Limits.zero_comp]
  have hseqE : (ShortComplex.mk fE gE hfgE).ShortExact :=
    ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (eqToIso hE'obj.symm) (eqToIso hEobj.symm) (eqToIso hXobj.symm))
      hseq
  obtain ⟨φ⟩ := sesExteriorDeterminant E' E EX fE gE hfgE hseqE hr' hr hrX
  refine ⟨TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (eqToIso hE'obj.symm) ≪≫
    TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf
      ((SheafOfModules.exteriorPower X.sheaf 4).mapIso (eqToIso hXobj.symm)) ≪≫
    φ ≪≫
    (SheafOfModules.exteriorPower X.sheaf 5).mapIso (eqToIso hEobj)⟩

end HodgeAtoms
