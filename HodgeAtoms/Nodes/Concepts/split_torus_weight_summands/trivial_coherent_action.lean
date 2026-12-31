module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.CoherentActionTrivialization
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Topology.Sheaves.Presheaf

public noncomputable section

open CategoryTheory Limits Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z r

set_option backward.isDefEq.respectTransparency false



/-- The canonical trivialization of the trivial coherent action. -/
def CoherentActionTrivialization.refl {C : Type u} [Category.{v} C]
    (G : Cᵒᵖ ⥤ GrpCat.{r}) (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}) :
    CoherentActionTrivialization (trivialCoherentAction G F) where
  hom := Pseudofunctor.StrongTrans.id _
  isEquiv _ := inferInstanceAs (𝟭 _).IsEquivalence
  restrictIso := Pseudofunctor.StrongTrans.isoMk
    (fun _ => Iso.refl _) (fun f => by
      simp [Pseudofunctor.StrongTrans.id, Pseudofunctor.whiskerLeft]
      rfl)




end HodgeAtoms
