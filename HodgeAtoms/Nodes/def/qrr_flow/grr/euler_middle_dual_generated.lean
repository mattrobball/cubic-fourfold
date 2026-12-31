module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Flat
public import StacksFrontier.AlgebraicGeometry.ProjEulerSequence.Exactness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_tautological_quotient.scheme_helpers
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TwistByInvertible
import StacksFrontier.AlgebraicGeometry.WeilDeRham.ProjectiveSpacePointClass
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Rank
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products

public noncomputable section

namespace HodgeAtoms

open CategoryTheory MonoidalCategory MonoidalClosed AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjEulerSequence
open Stacks.AlgebraicGeometry.ProjPolyChart

open CategoryTheory.Limits Opposite

/-- A quotient of a finite sum of copies of an invertible object onto the unit
gives a finite family of generators of the dual of that sum. -/
theorem qrrDualGeneratedOfEulerEpi {C : Type*} [Category C] [Preadditive C]
    [HasFiniteBiproducts C] [HasCoproducts.{0} C] [HasProducts.{0} C]
    [MonoidalCategory C] [MonoidalClosed C] [BraidedCategory C]
    {ι : Type} [Fintype ι] (L : C) (f : (⨁ fun _ : ι => L) ⟶ 𝟙_ C) (hf : Epi f)
    (ev : L ⊗ (ihom L).obj (𝟙_ C) ≅ 𝟙_ C) :
    ∃ p : (∐ fun _ : ι × ι => 𝟙_ C) ⟶ (ihom (⨁ fun _ : ι => L)).obj (𝟙_ C), Epi p := by
  let Z := fun _ : ι => L
  let D := (ihom L).obj (𝟙_ C)
  have isoC : (ihom (⨁ Z)).obj (𝟙_ C) ≅ ∐ (fun _ : ι => D) :=
    ((MonoidalClosed.internalHom.mapIso (biproduct.isoCoproduct Z).op).app (𝟙_ C)).symm ≪≫
    (MonoidalClosed.internalHom.flip.obj (𝟙_ C)).mapIso (opCoproductIsoProduct Z) ≪≫
    PreservesProduct.iso _ _ ≪≫
    (biproduct.isoProduct (fun _ : ι => D)).symm ≪≫ biproduct.isoCoproduct _
  have isoNest : (∐ fun _ : ι × ι =>
        𝟙_ C) ≅
      ∐ (fun _ : ι =>
        ∐ (fun _ : ι => 𝟙_ C)) :=
    { hom := Sigma.desc (fun p =>
        Sigma.ι (fun _ : ι => 𝟙_ C) p.2 ≫
        Sigma.ι (fun _ : ι =>
          ∐ (fun _ : ι => 𝟙_ C)) p.1),
      inv := Sigma.desc (fun i => Sigma.desc (fun j =>
        Sigma.ι (fun _ : ι × ι =>
          𝟙_ C) (i, j))),
      hom_inv_id := by
        apply Sigma.hom_ext
        rintro ⟨i, j⟩
        simp,
      inv_hom_id := by
        apply Sigma.hom_ext
        intro i
        apply Sigma.hom_ext
        intro j
        simp }
  let s₁ := Sigma.mapIso (fun _ : ι => ev.symm)
  let s₂ := (PreservesCoproduct.iso (tensorRight D) Z).symm ≪≫
    ((tensorRight D).mapIso (biproduct.isoCoproduct Z)).symm
  let p : (∐ fun _ : ι => 𝟙_ C) ⟶ D := s₁.hom ≫ s₂.hom ≫ (tensorRight D).map f ≫ (λ_ D).hom
  have : Epi p := by unfold p; infer_instance
  have : Epi (Limits.Sigma.map (fun _ : ι => p)) := Sigma.map_epi (fun _ : ι => p)
  exact ⟨isoNest.hom ≫ Limits.Sigma.map (fun _ : ι => p) ≫ isoC.inv, by infer_instance⟩

theorem qrrEulerMiddleDualGenerated (m : ℕ) :
    let X := projSpace ℂ m
    let V : X.Modules := twistMinusOneSum ℂ m
    ∃ G : ((ihom V).obj (𝟙_ X.Modules)).GeneratingSections, G.IsFiniteType := by
  let X := projSpace ℂ m
  let L : X.Modules := twistMinusOneFamily ℂ m 0
  have hL : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank L 1 := by
    have : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
        (projSpace ℂ m).sheaf.obj (projSpace ℂ m).ringCatSheaf.property
        (Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading ℂ m) (-1)) :=
      Stacks.WeilDeRham.isInvertible_twistingSheaf_polyGrading ℂ m (-1)
    show Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
      (Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading ℂ m) (-1)) 1
    exact Stacks.Chow.isFiniteLocallyFreeOfRank_one_of_isInvertible (X := projSpace ℂ m) _
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf X :=
    ⟨L, Stack.isFiniteLocallyFree_of_stacks_of_rank L 1 hL⟩
  have hi : TauCeti.SheafOfModules.IsInvertible L :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one E).mpr
      (Stack.rank_eq_of_isFiniteLocallyFreeOfRank_sheaf E 1 hL)
  have hev : IsIso ((ihom.ev L).app (SheafOfModules.unit X.ringCatSheaf)) :=
    SheafOfModules.isIso_evaluation_dual_of_isInvertible (R := X.sheaf) L
  let ev := @asIso _ _ _ _ _ hev
  obtain ⟨p, hp⟩ := qrrDualGeneratedOfEulerEpi 
    (C := SheafOfModules.{0} (Stacks.AlgebraicGeometry.ProjTrivialization.projRingSheaf (polyGrading ℂ m)))
    (ι := Fin (m+1)) L
    (eulerSurjection ℂ m) (epi_eulerSurjection ℂ m) ev
  let M := (ihom (twistMinusOneSum ℂ m)).obj (𝟙_ X.Modules)
  refine ⟨⟨Fin (m+1) × Fin (m+1), M.freeHomEquiv p, ?_⟩, ⟨inferInstance⟩⟩
  have key := M.freeHomEquiv.symm_apply_apply p
  exact (show Epi (M.freeHomEquiv.symm (M.freeHomEquiv p)) from by rw [key]; exact hp)

end HodgeAtoms
