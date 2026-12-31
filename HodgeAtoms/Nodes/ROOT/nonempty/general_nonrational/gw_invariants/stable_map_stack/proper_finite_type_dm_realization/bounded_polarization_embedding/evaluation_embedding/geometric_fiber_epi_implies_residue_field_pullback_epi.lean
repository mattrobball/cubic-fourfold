module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType
import StacksFrontier.AlgebraicGeometry.Modules.SpecFieldModules
import StacksFrontier.AlgebraicGeometry.Descent.UniversallyInjective.Exactness
import StacksFrontier.CategoryTheory.Functor.NatIsoMonoEpi
import StacksFrontier.AlgebraicGeometry.PicardBaseChange.Injectivity

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

/-- Surjectivity after every algebraically closed field-valued base change implies surjectivity
after pulling back to the residue field of any point of the source scheme. -/
@[blueprint "geometric_fiber_epi_implies_residue_field_pullback_epi"]
theorem geometric_fiber_epi_implies_residue_field_pullback_epi
    {X S : Scheme.{u}} (π : X ⟶ S) (M N : X.Modules)
    [M.IsQuasicoherent] [N.IsQuasicoherent]
    (φ : M ⟶ N)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      Epi ((Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst π s)).map φ))
    (x : X) :
    Epi ((Scheme.Modules.pullback (X.fromSpecResidueField x)).map φ) := by
  let κ : CommRingCat.{u} := X.residueField x
  let K : Type u := AlgebraicClosure ↥κ
  let φr : κ ⟶ CommRingCat.of K := CommRingCat.ofHom (algebraMap ↥κ K)
  let t : Spec (CommRingCat.of K) ⟶ Spec κ := Spec.map φr
  let r : Spec κ ⟶ X := X.fromSpecResidueField x
  let s : Spec (CommRingCat.of K) ⟶ S := t ≫ r ≫ π
  have hK := h K s
  let q : Spec (CommRingCat.of K) ⟶ pullback π s :=
    pullback.lift (t ≫ r) (𝟙 _) (by simp [s])
  have hq : q ≫ pullback.fst π s = t ≫ r := pullback.lift_fst _ _ _
  have htr : Epi ((Scheme.Modules.pullback (t ≫ r)).map φ) := by
    haveI : Epi ((Scheme.Modules.pullback (pullback.fst π s)).map φ) := hK
    have step : Epi ((Scheme.Modules.pullback q).map
        ((Scheme.Modules.pullback (pullback.fst π s)).map φ)) :=
      (inferInstance : (Scheme.Modules.pullback q).PreservesEpimorphisms).preserves _
    rw [← Functor.comp_map] at step
    have step2 : Epi ((Scheme.Modules.pullback (q ≫ pullback.fst π s)).map φ) :=
      (Stacks.CategoryTheory.NatIso.epi_map_iff (Scheme.Modules.pullbackComp q (pullback.fst π s)) φ).mp step
    rwa [hq] at step2
  have ht : Epi ((Scheme.Modules.pullback t).map ((Scheme.Modules.pullback r).map φ)) := by
    have step := (Stacks.CategoryTheory.NatIso.epi_map_iff (Scheme.Modules.pullbackComp t r).symm φ).mp htr
    simpa using step
  have hκ : IsField ↥κ := Field.toIsField _
  have hKf : IsField K := Field.toIsField _
  have hf : φr.hom.FaithfullyFlat :=
    Stacks.AlgebraicGeometry.PicardBaseChange.faithfullyFlat_of_field _
  haveI : (moduleSpecΓFunctor (R := κ)).IsEquivalence := by
    have heq := (Stacks.AlgebraicGeometry.SpecField.modulesEquiv hκ).isEquivalence_inverse
    rwa [Stacks.AlgebraicGeometry.SpecField.modulesEquiv_inverse] at heq
  haveI : (tilde.functor (CommRingCat.of K)).IsEquivalence :=
    Stacks.AlgebraicGeometry.SpecField.isEquivalence_tildeFunctor hKf
  haveI : (ModuleCat.extendScalars φr.hom).ReflectsEpimorphisms :=
    Stacks.ModuleCat.extendScalars_reflectsEpimorphisms_of_faithfullyFlat φr.hom hf
  haveI : (Scheme.Modules.pullback t).ReflectsEpimorphisms :=
    Functor.ReflectsEpimorphisms.of_iso (Stacks.AlgebraicGeometry.SpecField.pullbackIso hκ φr).symm
  exact Functor.epi_of_epi_map _ ht

end HodgeAtoms
