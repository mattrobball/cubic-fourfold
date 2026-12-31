module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.Algebra.DirectSum.Internal
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.LinearAlgebra.Quotient.Basic

public noncomputable section

open CategoryTheory
open scoped DirectSum TensorProduct

universe u

namespace HodgeAtoms.NativeFilteredGradedModuleCompletion

section

variable {C K : Type u} [Ring C] [AddCommGroup K] [Module C K]
  (G : ℤ → Submodule C K) (F : ℕ → Submodule C K) (hF : Antitone F)

/-- The tower of quotients `n ↦ G_w / (F_n ∩ G_w)` whose limit is the degree-`w` piece of the
completion. -/
@[expose]
def tower (w : ℤ) : Opposite ℕ ⥤ ModuleCat.{u} C where
  obj n := ModuleCat.of C (G w ⧸ (F n.unop).comap (G w).subtype)
  map {i j} f := ModuleCat.ofHom (Submodule.mapQ _ _ LinearMap.id
    (Submodule.comap_mono (hF (leOfHom f.unop))))
  map_id n := by
    apply ModuleCat.hom_ext
    exact Submodule.mapQ_id _
  map_comp {i j k} f g := by
    apply ModuleCat.hom_ext
    apply Submodule.linearMap_qext
    rfl

















end

section Map









end Map

section Bilinear











end Bilinear

end HodgeAtoms.NativeFilteredGradedModuleCompletion
