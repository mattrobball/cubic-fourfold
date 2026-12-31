module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- A locally free `LocalGeneratorsData` on a scheme `Z` whose local generator sets are all
equivalent to `I` gives an open neighborhood `U` of every point `z : Z` on which `M|_U` is
isomorphic to `SheafOfModules.free I`. -/
@[blueprint "local_generators_restrict_free"]
theorem localGeneratorsData_restrict_free
    {Z : Scheme.{u}} (M : Z.Modules) (I : Type u)
    (q : SheafOfModules.LocalGeneratorsData.{u} M) [hq : q.IsLocallyFreeData]
    (hI : ∀ j : q.I, Nonempty ((q.generators j).I ≃ I)) :
    ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj M ≅ SheafOfModules.free I) := by
  intro z
  obtain ⟨V, _, hV, hzV⟩ := q.coversTop (⊤ : Z.Opens) z (by trivial)
  obtain ⟨j, ⟨g⟩⟩ := (Sieve.mem_ofObjects_iff ..).mp hV
  let U : Z.Opens := q.X j
  have hzU : z ∈ U := (leOfHom g) hzV
  have : IsIso (q.generators j).π := hq.isIso j
  obtain ⟨eI⟩ := hI j
  refine ⟨U, hzU, ⟨?_⟩⟩
  let T : SheafOfModules (Z.ringCatSheaf.over U) ⥤ SheafOfModules (U : Scheme.{u}).ringCatSheaf :=
    (Scheme.Modules.overEquiv U).functor
  have : CategoryTheory.Limits.PreservesColimitsOfShape (Discrete I) T :=
    inferInstanceAs (CategoryTheory.Limits.PreservesColimitsOfShape (Discrete I)
      (Scheme.Modules.overEquiv U).functor)
  let η : SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf ≅
      T.obj (SheafOfModules.unit (Z.ringCatSheaf.over U)) :=
    (Scheme.Modules.restrictUnitIso U.ι).symm ≪≫
      (Scheme.Modules.overFunctorEquiv U).symm.app (SheafOfModules.unit Z.ringCatSheaf)
  exact ((Scheme.Modules.overFunctorEquiv U).symm.app M) ≪≫
    T.mapIso (asIso (q.generators j).π).symm ≪≫
    T.mapIso ((SheafOfModules.freeFunctor (R := Z.ringCatSheaf.over U)).mapIso
      (Equiv.toIso eI)) ≪≫
    (SheafOfModules.mapFreeIso (R := Z.ringCatSheaf.over U)
      (S := (U : Scheme.{u}).ringCatSheaf) T I η).symm

end HodgeAtoms
