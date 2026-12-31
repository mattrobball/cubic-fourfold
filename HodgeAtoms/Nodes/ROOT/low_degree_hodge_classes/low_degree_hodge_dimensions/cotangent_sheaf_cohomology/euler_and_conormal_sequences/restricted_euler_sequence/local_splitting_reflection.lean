module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms

/-- A two-term complex of sheaves of modules on a scheme which is split on each
member of an open cover is short exact, and its restriction to each member of the
cover is split. -/
theorem shortExactOfLocalSplittings {P : Scheme.{0}} {ι : Type*} (U : ι → P.Opens)
    (hU : ⨆ i : ι, U i = ⊤) {Ω S O : P.Modules} (ρ : Ω ⟶ S) (ε : S ⟶ O)
    (hsplit : ∀ i : ι,
      ∃ (hzero : (Scheme.Modules.restrictFunctor (U i).ι).map ρ ≫
          (Scheme.Modules.restrictFunctor (U i).ι).map ε = 0),
        Nonempty (ShortComplex.mk
          ((Scheme.Modules.restrictFunctor (U i).ι).map ρ)
          ((Scheme.Modules.restrictFunctor (U i).ι).map ε) hzero).Splitting) :
    ∃ (hcomp : ρ ≫ ε = 0),
      (ShortComplex.mk ρ ε hcomp).ShortExact ∧
      (∀ i : ι,
        Nonempty ((ShortComplex.mk ρ ε hcomp).map
          (Scheme.Modules.restrictFunctor (U i).ι)).Splitting) := by
  have hcomp : ρ ≫ ε = 0 := by
    refine Scheme.Modules.hom_ext_of_iSup_eq_top U hU fun i => ?_
    rw [(Scheme.Modules.restrictFunctor (U i).ι).map_comp,
      (Scheme.Modules.restrictFunctor (U i).ι).map_zero]
    exact (hsplit i).1
  have hsplit_all : ∀ i : ι,
      Nonempty ((ShortComplex.mk ρ ε hcomp).map
        (Scheme.Modules.restrictFunctor (U i).ι)).Splitting := fun i => (hsplit i).2
  let C : ShortComplex P.Modules := ShortComplex.mk ρ ε hcomp
  have hmono : Mono ρ := by
    constructor; intro Z f₁ f₂ hf
    refine Scheme.Modules.hom_ext_of_iSup_eq_top U hU fun i => ?_
    let W := Scheme.Modules.restrictFunctor (U i).ι
    have : Mono (W.map ρ) := (hsplit_all i).some.shortExact.mono_f
    exact (cancel_mono (W.map ρ)).mp (by rw [← W.map_comp, ← W.map_comp, hf])
  have hepi : Epi ε := by
    constructor; intro Z f₁ f₂ hf
    refine Scheme.Modules.hom_ext_of_iSup_eq_top U hU fun i => ?_
    let W := Scheme.Modules.restrictFunctor (U i).ι
    have : Epi (W.map ε) := (hsplit_all i).some.shortExact.epi_g
    exact (cancel_epi (W.map ε)).mp (by rw [← W.map_comp, ← W.map_comp, hf])
  have hexact : C.Exact := by
    rw [ShortComplex.exact_iff_isZero_homology]
    refine (Scheme.Modules.isZero_iff_of_iSup_eq_top U hU C.homology).2 fun i => ?_
    let W := Scheme.Modules.restrictFunctor (U i).ι
    exact (C.mapHomologyIso W).isZero_iff.mp
      ((ShortComplex.exact_iff_isZero_homology _).1 (hsplit_all i).some.shortExact.exact)
  exact ⟨hcomp, ⟨hexact⟩, hsplit_all⟩

/-- A sheaf of modules on a scheme which is free of finite rank on each member of
an open cover is finite locally free. -/
theorem isFiniteLocallyFreeOfRestrictFreeCover {P : Scheme.{0}} {ι : Type}
    (U : ι → P.Opens) (hU : ⨆ i : ι, U i = ⊤) (M : P.Modules)
    (htriv : ∀ i : ι, ∃ I : Type, Finite I ∧
      Nonempty ((Scheme.Modules.restrictFunctor (U i).ι).obj M ≅ SheafOfModules.free I)) :
    Scheme.Modules.isFiniteLocallyFree P M := by
  let cov : P.OpenCover := P.openCoverOfIsOpenCover U (TopologicalSpace.IsOpenCover.mk hU)
  refine (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover M).2 ⟨cov, fun i => ?_⟩
  obtain ⟨I, hI, ⟨e⟩⟩ := htriv i
  exact ⟨I, hI, ⟨((Scheme.Modules.restrictFunctorIsoPullback (U i).ι).app M).symm ≪≫ e⟩⟩

end HodgeAtoms
