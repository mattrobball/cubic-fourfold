module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.QuasiIsoOfLocalSections

public section
open CategoryTheory Opposite HomologicalComplex DerivedCategory
namespace HodgeAtoms.Stack
universe w

/-- Recover the cycles for the connecting map from two section equations.
Testing the third comparison modulo boundaries suffices. -/
theorem sheafBoundary_lift_opcycles
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasDerivedCategory.{w} (SheafOfModules.{w} R)]
    {S : ShortComplex (CochainComplex (SheafOfModules.{w} R) ℤ)} (hS : S.ShortExact)
    {L : CochainComplex (SheafOfModules.{w} R) ℤ} (r : S.X₃ ⟶ L) [IsIso (Q.map r)]
    (V : C) (z : (L.cycles (-1)).val.obj (op V))
    (y : (S.X₂.X (-1)).val.obj (op V)) (m : (S.X₁.X 0).val.obj (op V))
    (hm : (S.X₂.d (-1) 0).val.app (op V) y = (S.f.f 0).val.app (op V) m)
    (hz : ((S.g ≫ r).f (-1) ≫ L.pOpcycles (-1)).val.app (op V) y =
      (L.pOpcycles (-1)).val.app (op V) ((L.iCycles (-1)).val.app (op V) z)) :
    let H := DerivedCategory.homologyFunctor (SheafOfModules.{w} R) (-1)
    let π := L.homologyπ (-1) ≫ (homologyFunctorFactors _ (-1)).inv.app L
    let t := H.map (inv (Q.map r)) ≫ (homologyFunctorFactors _ (-1)).hom.app S.X₃
    ∃ (x : (S.X₃.cycles (-1)).val.obj (op V)) (u : (S.X₁.cycles 0).val.obj (op V)),
      (S.g.f (-1)).val.app (op V) y = (S.X₃.iCycles (-1)).val.app (op V) x ∧
      (S.X₁.iCycles 0).val.app (op V) u = m ∧
      (π ≫ t).val.app (op V) z = (S.X₃.homologyπ (-1)).val.app (op V) x := by
  intro H π t
  let ev := SheafOfModules.evaluation.{w} R (op V)
  have inj {A B : SheafOfModules.{w} R} (f : A ⟶ B) [Mono f] :
      Function.Injective (f.val.app (op V)) :=
    (ModuleCat.mono_iff_injective (ev.map f)).mp inferInstance
  have hu : (S.X₁.d 0 1).val.app (op V) m = 0 := by
    have := hS.mono_f
    apply inj (S.f.f 1)
    rw [map_zero]
    have eq := congrArg (fun f => f.val.app (op V) m) (S.f.comm 0 1)
    have hzero := congrArg (fun f => f.val.app (op V) y) (S.X₂.d_comp_d (-1) 0 1)
    exact eq.symm.trans ((congrArg ((S.X₂.d 0 1).val.app (op V)) hm.symm).trans hzero)
  have hx : (S.X₃.d (-1) 0).val.app (op V) ((S.g.f (-1)).val.app (op V) y) = 0 := by
    have eq := congrArg (fun f => f.val.app (op V) y) (S.g.comm (-1) 0)
    have hzero := congrArg (fun f => (f.f 0).val.app (op V) m) S.zero
    exact eq.trans ((congrArg ((S.g.f 0).val.app (op V)) hm).trans hzero)
  obtain ⟨u, eu⟩ := Stacks.SheafOfModules.exists_iCycles_section S.X₁ 0 1 (by decide) (op V) m hu
  obtain ⟨x, ex⟩ := Stacks.SheafOfModules.exists_iCycles_section S.X₃ (-1) 0 (by decide) (op V) _ hx
  refine ⟨x, u, ex.symm, eu, ?_⟩
  have ht : t ≫ homologyMap r (-1) = (homologyFunctorFactors _ (-1)).hom.app L := by
    dsimp only [t, H]
    rw [Category.assoc, ← homologyFunctorFactors_hom_naturality, ← Functor.map_comp_assoc,
      IsIso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have hi : IsIso (homologyMap r (-1)) := by
    have he := homologyFunctorFactors_hom_naturality r (-1)
    have : IsIso ((homologyFunctorFactors _ (-1)).hom.app S.X₃ ≫ homologyMap r (-1)) := by
      rw [← he]
      infer_instance
    exact IsIso.of_isIso_comp_left ((homologyFunctorFactors _ (-1)).hom.app S.X₃) _
  apply inj (homologyMap r (-1) ≫ L.homologyι (-1))
  have e₁ : (π ≫ t) ≫ homologyMap r (-1) ≫ L.homologyι (-1) =
      L.iCycles (-1) ≫ L.pOpcycles (-1) := by
    rw [Category.assoc, ← Category.assoc t, ht]
    simp [π]
  have e₂ : S.X₃.homologyπ (-1) ≫ homologyMap r (-1) ≫ L.homologyι (-1) =
      S.X₃.iCycles (-1) ≫ r.f (-1) ≫ L.pOpcycles (-1) := by
    rw [homologyι_naturality, ← Category.assoc, homology_π_ι, Category.assoc, p_opcyclesMap]
  exact (congrArg (fun f => f.val.app (op V) z) e₁).trans (hz.symm.trans
    ((congrArg ((r.f (-1) ≫ L.pOpcycles (-1)).val.app (op V)) ex.symm).trans
      (congrArg (fun f => f.val.app (op V) x) e₂.symm)))

end HodgeAtoms.Stack
