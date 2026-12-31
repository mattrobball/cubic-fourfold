module

public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.OpenImmersion
public import StacksFrontier.Topology.Sheaves.Modules.LocallyFree
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.ModuleFacts
import StacksFrontier.AlgebraicGeometry.Different.TheDifferent.SmoothFormula
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

public section
open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFreeOfRank)
open Stacks.AlgebraicGeometry.Scheme.Hom (relativeDifferentials relativeDifferentialsMap)

namespace HodgeAtoms

/-- A marking has a smooth curve neighborhood and a cotangent line,
also when the base is identified by transport along an equality. -/
theorem qrrCoverResidue_mark {S Z : Scheme.{0}} {n : ℕ}
    (P : TauCeti.AlgebraicGeometry.PointedPrestableFamily S n) (i : Fin n) (h : S = Z) :
    let g := P.toBase ≫ eqToHom h
    let s := eqToHom h.symm ≫ P.marking i
    IsSeparated g ∧ IsClosedImmersion s ∧ s ≫ g = 𝟙 Z ∧
    IsFiniteLocallyFreeOfRank.{0,0,0} ((Scheme.Modules.pullback s).obj (relativeDifferentials g)) 1 ∧
    ∃ U : P.total.Opens, Set.range s ⊆ (U : Set P.total) ∧ SmoothOfRelativeDimension 1 (U.ι ≫ g) := by
  subst Z
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  let U := P.toBase.smoothLocus
  have hU : SmoothOfRelativeDimension 1 (U.ι ≫ P.toBase) := inferInstance
  refine ⟨inferInstance, inferInstance, P.marking_comp_toBase i, ?_,
    U, P.range_marking_subset_smoothLocus i, hU⟩
  have hs : Set.range (P.marking i) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact P.range_marking_subset_smoothLocus i
  let t := IsOpenImmersion.lift U.ι (P.marking i) hs
  have ht : t ≫ U.ι = P.marking i := IsOpenImmersion.lift_fac _ _ _
  let a := relativeDifferentialsMap U.ι P.toBase (U.ι ≫ P.toBase) (𝟙 S) (by simp)
  have : IsIso a := Stacks.AlgebraicGeometry.Scheme.Hom.isIso_relativeDifferentialsMap_of_isOpenImmersion
    U.ι P.toBase (U.ι ≫ P.toBase) (𝟙 S) (by simp)
  let e := (Scheme.Modules.pullbackCongr ht).symm.app (relativeDifferentials P.toBase) ≪≫
    (Scheme.Modules.pullbackComp t U.ι).symm.app _ ≪≫ (Scheme.Modules.pullback t).mapIso (asIso a)
  have := Stacks.Discriminant.isFiniteLocallyFreeOfRank_relativeDifferentials (U.ι ≫ P.toBase) 1
  exact IsFiniteLocallyFreeOfRank.of_iso e.symm
    (Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_pullback t
      (relativeDifferentials (U.ι ≫ P.toBase)) 1)

end HodgeAtoms
