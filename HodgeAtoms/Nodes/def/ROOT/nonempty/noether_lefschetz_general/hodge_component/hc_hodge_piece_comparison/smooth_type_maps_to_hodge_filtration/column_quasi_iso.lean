module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.HolomorphicDeRham
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.local_dolbeault_exactness
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.wedge_alternating
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex
public import Mathlib.Algebra.Category.Grp.Adjunctions

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff HodgeAtoms.ExteriorPower

namespace HodgeAtoms

/-- The chart-normalized holomorphic de Rham augmentation resolves the additive Dolbeault column. -/
@[blueprint "holomorphic_de_rham_dolbeault_column_quasi_iso"]
theorem holomorphicDeRhamDolbeaultColumnQuasiIso
    (X : Over (Spec (CommRingCat.of ℂ))) (d a : ℕ) [SmoothOfRelativeDimension d X.hom]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)] :
    let Y := ComplexPoint X
    let J := Opens.grothendieckTopology (TopCat.of Y)
    let I := sheafCompose J (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})
    letI : I.PreservesZeroMorphisms := ⟨fun _ _ => by ext; rfl⟩
    let D := dolbeaultSheafComplex (E := Fin d → ℂ) Y a
    let L := (I.mapHomologicalComplex (ComplexShape.up ℕ)).obj D
    let B := holomorphicExteriorCotangentBundle d a (E := Fin d → ℂ) (by simp) Y
    let Z := B.1
    letI : Z.IsContMDiff (modelWithCornersSelf ℂ (Fin d → ℂ)) ω := ⟨B.2.1⟩
    let G := TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ)
      (⋀[ℂ]^a ((Fin d → ℂ) →L[ℂ] ℂ)) Z.Fiber
    ∀ (e : G ⟶ D.X 0) (φ : holomorphicDeRhamSheaf X d a ≅ I.obj G)
      (_hEval : ∀ (U : Opens Y) (s : G.obj.obj (op U)) (x : U) (v : Fin a → (Fin d → ℂ)),
        (e.hom.app (op U) s).val.val x v = holomorphicFormValue d a Y U s x v)
      (hZero : (φ.hom ≫ I.map e) ≫ I.map (D.d 0 1) = 0),
      QuasiIso ((CochainComplex.fromSingle₀Equiv L (holomorphicDeRhamSheaf X d a)).symm
        ⟨φ.hom ≫ I.map e, hZero⟩) := by
  intro Y J I D L B Z G e φ hEval hZero
  let f := (CochainComplex.fromSingle₀Equiv L (holomorphicDeRhamSheaf X d a)).symm
    ⟨φ.hom ≫ I.map e, hZero⟩
  obtain ⟨native, _, hMono, ⟨hNativeZero, hNativeExact⟩, _, _, hSuccessor,
    φNative, eNative, hFactor, hEvalNative, _, _, _⟩ := localDolbeaultExactness d a Y
  have hEvaluator : eNative = e := by
    apply Sheaf.hom_ext
    ext U s
    apply Subtype.ext
    apply Subtype.ext
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    exact (hEvalNative U.unop s x v).trans (hEval U.unop s x v).symm
  have hDegreeZero : QuasiIsoAt f 0 := by
    apply (CochainComplex.quasiIsoAt₀_iff f).2
    apply (ShortComplex.quasiIso_iff_of_zeros
      ((HomologicalComplex.shortComplexFunctor' _ (ComplexShape.up ℕ) 0 0 1).map f)
      (HomologicalComplex.single_obj_d (ComplexShape.up ℕ) 0 _ 0 0)
      (HomologicalComplex.single_obj_d (ComplexShape.up ℕ) 0 _ 0 1)
      (L.shape _ _ (by simp))).2
    have hf : f.f 0 = φ.hom ≫ I.map e :=
      CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ hZero
    let i := φ ≪≫ φNative.symm
    have hNativeFactor : native = φNative.hom ≫ I.map eNative := hFactor
    have hi : i.hom ≫ native = f.f 0 := by
      rw [hf, hNativeFactor, hEvaluator]
      simp [i, Category.assoc]
    let := hMono
    have hMonoF : Mono (f.f 0) := by
      rw [← hi]
      exact mono_comp _ _
    refine ⟨?_, hMonoF⟩
    refine ShortComplex.exact_of_iso
      (S₁ := ShortComplex.mk native (L.d 0 1) hNativeZero) ?_ hNativeExact
    refine ShortComplex.isoMk i.symm (Iso.refl _) (Iso.refl _) ?_ ?_
    · change i.inv ≫ f.f 0 = native ≫ 𝟙 _
      rw [← hi]
      simp
    · change 𝟙 _ ≫ L.d 0 1 = L.d 0 1 ≫ 𝟙 _
      simp
  refine (quasiIso_iff f).2 fun i => ?_
  cases i with
  | zero => exact hDegreeZero
  | succ r =>
    exact (quasiIsoAt_iff_exactAt f (r + 1)
      (CochainComplex.exactAt_succ_single_obj _ r)).2 (hSuccessor r)

end HodgeAtoms
