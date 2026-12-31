module

import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Homology.QuasiIso
public import StacksFrontier.Homology.Perfect.Defs
public import StacksFrontier.Homology.Injectives.KInjective.RealizeDerivedIso
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

public noncomputable section
open CategoryTheory CategoryTheory.Limits
open Stacks.StacksDraft.Perfect

namespace HodgeAtoms.Stack
universe v

/-- For an exact fully faithful left adjoint from modules, a K-injective complex
reconstructed by the counit has perfect sections precisely when it has a bounded
model reconstructed termwise from finite projective sections. -/
theorem perfect_sections_iff_bounded_counit_model
    {R : Type*} [Ring R] {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] [HasDerivedCategory (ModuleCat.{v} R)]
    {L : ModuleCat.{v} R ⥤ C} {G : C ⥤ ModuleCat.{v} R}
    [L.Additive] [G.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (adj : L ⊣ G) [IsIso adj.unit]
    (I : CochainComplex C ℤ) [I.IsKInjective]
    (hI : QuasiIso ((NatTrans.mapHomologicalComplex adj.counit (ComplexShape.up ℤ)).app I)) :
    IsPerfect (DerivedCategory.Q.obj ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) ↔
      ∃ (E : CochainComplex C ℤ) (a b : ℤ), E.IsStrictlyGE a ∧ E.IsStrictlyLE b ∧
        (∀ n, IsIso (adj.counit.app (E.X n))) ∧
        (∀ n, Module.Finite R (G.obj (E.X n))) ∧
        (∀ n, Module.Projective R (G.obj (E.X n))) ∧
        Nonempty (DerivedCategory.Q.obj I ≅ DerivedCategory.Q.obj E) := by
  let Gc := G.mapHomologicalComplex (ComplexShape.up ℤ)
  let Lc := L.mapHomologicalComplex (ComplexShape.up ℤ)
  let ε := NatTrans.mapHomologicalComplex adj.counit (ComplexShape.up ℤ)
  have : L.Full := adj.fullyFaithfulLOfIsIsoUnit.full
  have : L.Faithful := adj.fullyFaithfulLOfIsIsoUnit.faithful
  constructor
  · rintro ⟨P, a, b, ha, hb, hf, hp, ⟨e⟩⟩
    refine ⟨Lc.obj P, a, b, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn =>
        L.map_isZero ((CochainComplex.isStrictlyGE_iff P a).mp ha n hn)
    · exact (CochainComplex.isStrictlyLE_iff _ _).mpr fun n hn =>
        L.map_isZero ((CochainComplex.isStrictlyLE_iff P b).mp hb n hn)
    · exact fun n => adj.isIso_counit_app_of_iso (Iso.refl (L.obj (P.X n)))
    · intro n
      have : Module.Finite R ((𝟭 (ModuleCat.{v} R)).obj (P.X n)) := hf n
      exact Module.Finite.equiv (asIso (adj.unit.app (P.X n))).toLinearEquiv
    · intro n
      have : Module.Projective R ((𝟭 (ModuleCat.{v} R)).obj (P.X n)) := hp n
      exact Module.Projective.of_equiv' (asIso (adj.unit.app (P.X n))).toLinearEquiv
    · have hi : IsIso (DerivedCategory.Q.map (ε.app I)) :=
        (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hI
      exact ⟨(asIso (DerivedCategory.Q.map (ε.app I))).symm ≪≫
        (L.mapDerivedCategoryFactors.app (Gc.obj I)).symm ≪≫
        L.mapDerivedCategory.mapIso e ≪≫ L.mapDerivedCategoryFactors.app P⟩
  · rintro ⟨E, a, b, ha, hb, he, hf, hp, ⟨e⟩⟩
    obtain ⟨f, hq, -⟩ := Stacks.CochainComplex.exists_quasiIso_of_isKInjective_of_iso E I e.symm
    have : ∀ n, IsIso ((ε.app E).f n) := he
    have : IsIso (ε.app E) := HomologicalComplex.Hom.isIso_of_components _
    have hcomp : QuasiIso ((Lc.map (Gc.map f)) ≫ ε.app I) := by
      change QuasiIso (((G ⋙ L).mapHomologicalComplex (ComplexShape.up ℤ)).map f ≫ ε.app I)
      rw [ε.naturality f]
      change QuasiIso (ε.app E ≫ f)
      infer_instance
    have hLG := quasiIso_of_comp_right (Lc.map (Gc.map f)) (ε.app I)
    have : L.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels L
    have hG := (HomologicalComplex.quasiIso_map_iff_of_preservesHomology (Gc.map f) L).mp hLG
    have : IsIso (DerivedCategory.Q.map (Gc.map f)) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hG
    refine ⟨Gc.obj E, a, b, ?_, ?_, hf, hp, ⟨(asIso (DerivedCategory.Q.map (Gc.map f))).symm⟩⟩
    · exact (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn =>
        G.map_isZero ((CochainComplex.isStrictlyGE_iff E a).mp ha n hn)
    · exact (CochainComplex.isStrictlyLE_iff _ _).mpr fun n hn =>
        G.map_isZero ((CochainComplex.isStrictlyLE_iff E b).mp hb n hn)

end HodgeAtoms.Stack
