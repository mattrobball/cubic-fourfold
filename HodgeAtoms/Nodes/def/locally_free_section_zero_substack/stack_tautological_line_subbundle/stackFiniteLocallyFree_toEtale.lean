module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePresheaf
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section EtaleRestriction

variable {Y : StackInGroupoids.{u}}

/-- The small étale sheaf of modules on `Y_et` associated to a Cartesian finite locally free
module `F` on `Y`. -/
def stackFiniteLocallyFree_toEtale (F : StackFiniteLocallyFreeModule Y) :
    SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor) :=
  let R := structureSheaf Y.toSchPseudofunctor
  let hInj : Presheaf.IsLocallyInjective (etaleTopology Y.toSchPseudofunctor) (𝟙 R.obj) :=
    ⟨fun x y h => by
      have hxy : x = y := h
      subst hxy
      have htop : Presheaf.equalizerSieve (F := R.obj) x x = ⊤ := by
        ext W g; simp [Presheaf.equalizerSieve]
      rw [htop]; exact GrothendieckTopology.top_mem _ _⟩
  let hSurj : Presheaf.IsLocallySurjective (etaleTopology Y.toSchPseudofunctor) (𝟙 R.obj) :=
    ⟨fun s => by
      have htop : Presheaf.imageSieve (𝟙 R.obj) s = ⊤ := by
        ext W g; simp [Presheaf.imageSieve]
      rw [htop]; exact GrothendieckTopology.top_mem _ _⟩
  let sh := @PresheafOfModules.sheafification.{u + 1} _ _ (etaleTopology Y.toSchPseudofunctor)
    R.obj R (𝟙 R.obj) hInj hSurj _ _
  (PresheafOfModules.pullback.{u + 1} (F := 𝟭 _)
      (toSheafify (etaleTopology Y.toSchPseudofunctor)
        (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)) ⋙ sh).obj
    (stackFiniteLocallyFree_etalePresheaf F.carrier)

end EtaleRestriction

end HodgeAtoms.Stack
