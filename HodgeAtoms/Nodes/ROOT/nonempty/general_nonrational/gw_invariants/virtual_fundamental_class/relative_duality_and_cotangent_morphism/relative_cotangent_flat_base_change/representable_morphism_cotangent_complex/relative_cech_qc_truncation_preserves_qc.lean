module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import Mathlib.Data.Fintype.Order
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Order.SuccPred.Int
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Topology.Algebra.Group.ZPow
import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Topology.UniformSpace.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import TauCeti.AlgebraicGeometry.Stack.Basic

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u v w

/-- Cohomological truncation preserves quasi-coherence of cohomology sheaves. -/
@[blueprint "relative_cech_qc_truncation_preserves_qc"]
theorem relativeCechQuasicoherentTruncationPreservesQC
    {C : Type u} [Category.{w} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{v}}
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    [∀ (X : C), HasWeakSheafify (J.over X) AddCommGrpCat.{v}]
    [∀ (X : C), (J.over X).WEqualsLocallyBijective AddCommGrpCat.{v}]
    [HasDerivedCategory.{v} (SheafOfModules.{v} R)]
    (M : DerivedCategory (SheafOfModules.{v} R))
    (hqc : ∀ j : ℤ, SheafOfModules.isQuasicoherent R
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) j).obj M))
    (k n : ℤ) (hM : M.IsLE n) :
    ((DerivedCategory.TStructure.t.truncGE k).obj M).IsLE n ∧
    ∀ j : ℤ, SheafOfModules.isQuasicoherent R
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) j).obj
        ((DerivedCategory.TStructure.t.truncGE k).obj M)) := by
  refine ⟨?_, ?_⟩
  · have := hM
    infer_instance
  · intro j
    by_cases hjk : k ≤ j
    · -- H^j(τ_{≥k} M) ≅ H^j(M), so transport the quasicoherent data of H^j(M).
      have hmap : IsIso ((HomologicalComplexUpToQuasiIso.homologyFunctor _
          (ComplexShape.up ℤ) j).map
          ((DerivedCategory.TStructure.t.truncGEπ k).app M)) :=
        DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app M hjk
      let e := asIso ((HomologicalComplexUpToQuasiIso.homologyFunctor _
          (ComplexShape.up ℤ) j).map
          ((DerivedCategory.TStructure.t.truncGEπ k).app M))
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
    · -- j < k: H^j(τ_{≥k} M) = 0, and a zero sheaf of modules is quasi-coherent.
      have hjk' : j < k := by omega
      have : ((DerivedCategory.TStructure.t.truncGE k).obj M).IsGE k :=
        CategoryTheory.Triangulated.TStructure.isGE_truncGE_obj
          (DerivedCategory.TStructure.t) M k k (le_refl k)
      have hN : IsZero ((HomologicalComplexUpToQuasiIso.homologyFunctor _
          (ComplexShape.up ℤ) j).obj ((DerivedCategory.TStructure.t.truncGE k).obj M)) :=
        DerivedCategory.isZero_of_isGE ((DerivedCategory.TStructure.t.truncGE k).obj M) k j hjk'
      have hPZM : ∀ (X : C), (SheafOfModules.overFunctor R X).PreservesZeroMorphisms := by
        intro X
        refine ⟨fun M₁ M₂ => ?_⟩
        apply SheafOfModules.hom_ext
        apply PresheafOfModules.hom_ext
        intro U
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro m
        rfl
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
      · have hNZ : IsZero (((HomologicalComplexUpToQuasiIso.homologyFunctor _
            (ComplexShape.up ℤ) j).obj
              ((DerivedCategory.TStructure.t.truncGE k).obj M)).over X) :=
          Functor.map_isZero (SheafOfModules.overFunctor R X) hN
        let gen : (((HomologicalComplexUpToQuasiIso.homologyFunctor _
            (ComplexShape.up ℤ) j).obj
              ((DerivedCategory.TStructure.t.truncGE k).obj M)).over X).GeneratingSections :=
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

end HodgeAtoms.Stack
