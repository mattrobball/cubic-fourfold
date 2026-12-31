module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits

universe u v w

section

variable {C : Type u} [Category.{w} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{v}}
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    [∀ (X : C), HasWeakSheafify (J.over X) AddCommGrpCat.{v}]
    [∀ (X : C), (J.over X).WEqualsLocallyBijective AddCommGrpCat.{v}]

omit [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}] in
/-- A zero sheaf of modules is quasi-coherent. -/
theorem isQuasicoherent_of_zero_object (N : SheafOfModules.{v} R) (hN : IsZero N) :
    SheafOfModules.isQuasicoherent R N := by
  refine ⟨⟨?_⟩⟩
  refine
    { I := C,
      X := id,
      coversTop := fun X => ?_,
      presentation := fun X => ?_ }
  · apply GrothendieckTopology.covering_of_eq_top J
    apply Sieve.ext
    intro Z f
    show (∃ i : C, Nonempty (Z ⟶ i)) ↔ True
    exact ⟨fun _ => trivial, fun _ => ⟨Z, ⟨𝟙 Z⟩⟩⟩
  · haveI : (SheafOfModules.overFunctor R X).PreservesZeroMorphisms := by
      refine ⟨fun M₁ M₂ => ?_⟩
      apply SheafOfModules.hom_ext
      apply PresheafOfModules.hom_ext
      intro U
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro m
      rfl
    have hNZ : IsZero (N.over X) :=
      Functor.map_isZero (SheafOfModules.overFunctor R X) hN
    let gen : (N.over X).GeneratingSections :=
      { I := PEmpty.{v + 1},
        s := PEmpty.elim,
        epi := ⟨fun g h _ => by rw [hNZ.eq_zero_of_src g, hNZ.eq_zero_of_src h]⟩ }
    have hK : IsZero (kernel gen.π) :=
      IsZero.of_mono (kernel.ι gen.π) (TauCeti.SheafOfModules.isZero_free PEmpty.{v + 1})
    refine ⟨gen, ?_⟩
    exact
      { I := PEmpty.{v + 1},
        s := PEmpty.elim,
        epi := ⟨fun g h _ => by rw [hK.eq_zero_of_src g, hK.eq_zero_of_src h]⟩ }

omit [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}] in
private theorem isQuasicoherent_of_isZero (N : SheafOfModules.{v} R) (hN : IsZero N) :
    SheafOfModules.isQuasicoherent R N := isQuasicoherent_of_zero_object N hN

/-- The upper cohomological truncation `truncLT k` of a derived complex whose cohomology
sheaves are quasi-coherent again has quasi-coherent cohomology sheaves. -/
@[blueprint "relative_cech_qc_truncLT_preserves_qc"]
theorem relativeCechQcTruncLTPreservesQC
    [HasDerivedCategory.{v} (SheafOfModules.{v} R)]
    (M : DerivedCategory (SheafOfModules.{v} R))
    (hqc : ∀ j : ℤ, SheafOfModules.isQuasicoherent R
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) j).obj M))
    (k : ℤ) (j : ℤ) :
    SheafOfModules.isQuasicoherent R
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) j).obj
        ((DerivedCategory.TStructure.t.truncLT k).obj M)) := by
  by_cases hjk : j < k
  · have hι : IsIso ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) j).map
        ((DerivedCategory.TStructure.t.truncLTι k).app M)) :=
      DerivedCategory.isIso_homologyFunctor_map_truncLTι_app M hjk
    let e := (asIso ((HomologicalComplexUpToQuasiIso.homologyFunctor _
        (ComplexShape.up ℤ) j).map ((DerivedCategory.TStructure.t.truncLTι k).app M))).symm
    obtain ⟨⟨q⟩⟩ := hqc j
    refine ⟨⟨{ I := q.I, X := q.X, coversTop := q.coversTop, presentation := fun i => ?_ }⟩⟩
    let f := ((SheafOfModules.overFunctor R (q.X i)).mapIso e).hom
    have hf : (q.presentation i).generators.π ≫ f =
        ((q.presentation i).generators.ofEpi f).π := by
      simp
    exact
      { generators := (q.presentation i).generators.ofEpi f,
        relations := (SheafOfModules.GeneratingSections.equivOfIso
          ((kernelCompMono _ f).symm.trans (kernelIsoOfEq hf))).toFun
          (q.presentation i).relations }
  · apply isQuasicoherent_of_isZero
    have : ((DerivedCategory.TStructure.t.truncLT k).obj M).IsLE (k - 1) :=
      (inferInstance : DerivedCategory.TStructure.t.IsLE
        ((DerivedCategory.TStructure.t.truncLT k).obj M) (k - 1))
    exact DerivedCategory.isZero_of_isLE _ (k - 1) j (by omega)

end

end HodgeAtoms.Stack
