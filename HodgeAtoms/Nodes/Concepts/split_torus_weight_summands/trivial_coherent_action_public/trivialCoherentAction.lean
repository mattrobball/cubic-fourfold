module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Sheaves.Presheaf

@[expose] public noncomputable section

open CategoryTheory Limits Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z r

set_option backward.isDefEq.respectTransparency false

/-- The trivial coherent action of a group presheaf `G` on a pseudofunctor `F` over `C`:
every group element acts by the identity, via precomposition with `Grothendieck.forget`. -/
@[blueprint "trivial_coherent_action"]
def trivialCoherentAction {C : Type u} [Category.{v} C]
    (G : Cᵒᵖ ⥤ GrpCat.{r}) (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}) :
    CoherentGroupPresheafAction G F where
  action := (Grothendieck.forget (deloopedPresheaf G)).toPseudofunctor.comp F
  restrict := by
    let P := G.singleObjSection.toFunctor.toPseudofunctor.comp
      ((Grothendieck.forget (deloopedPresheaf G)).toPseudofunctor.comp F)
    change P = F
    have hpre : P.toPrelaxFunctor = F.toPrelaxFunctor := by
      rcases F with ⟨⟨⟨⟨obj, map⟩, map₂⟩, map₂_id, map₂_comp⟩, mapId, mapComp, _, _, _, _, _⟩
      dsimp [P, Pseudofunctor.comp, Functor.toPseudofunctor,
        CategoryTheory.pseudofunctorOfIsLocallyDiscrete, PrelaxFunctor.comp,
        PrelaxFunctorStruct.comp, Prefunctor.comp]
      congr 1
      congr 1
      funext a b f g e
      obtain rfl : f = g := LocallyDiscrete.eq_of_hom e
      obtain rfl : e = 𝟙 _ := Subsingleton.elim _ _
      rfl
    have hId : ∀ a, HEq (P.mapId a) (F.mapId a) := fun a => heq_of_eq (by
      apply Iso.ext
      change F.map₂ (𝟙 (𝟙 a)) ≫ F.map₂ (𝟙 (𝟙 a)) ≫ (F.mapId a).hom = (F.mapId a).hom
      rw [F.map₂_id, Category.id_comp, Category.id_comp])
    have hComp : ∀ {a b c} (f : a ⟶ b) (g : b ⟶ c), HEq (P.mapComp f g) (F.mapComp f g) :=
      fun {a b c} f g => heq_of_eq (by
        apply Iso.ext
        change F.map₂
            ((Grothendieck.forget (deloopedPresheaf G)).toPseudofunctor.map₂
              (G.singleObjSection.toFunctor.toPseudofunctor.mapComp f g).hom) ≫
            F.map₂ (𝟙 (f ≫ g)) ≫ (F.mapComp f g).hom = (F.mapComp f g).hom
        have h1 :
            (Grothendieck.forget (deloopedPresheaf G)).toPseudofunctor.map₂
              (G.singleObjSection.toFunctor.toPseudofunctor.mapComp f g).hom =
            𝟙 (f ≫ g) := Subsingleton.elim _ _
        rw [h1]
        change F.map₂ (𝟙 (f ≫ g)) ≫ F.map₂ (𝟙 (f ≫ g)) ≫ (F.mapComp f g).hom = (F.mapComp f g).hom
        rw [F.map₂_id, Category.id_comp, Category.id_comp])
    rcases P with ⟨preP, mapIdP, mapCompP, _, _, _, _, _⟩
    rcases F with ⟨preF, mapIdF, mapCompF, _, _, _, _, _⟩
    dsimp only at hpre hId hComp
    subst hpre
    congr 1
    · funext a; exact eq_of_heq (hId a)
    · funext a b c f g; exact eq_of_heq (hComp f g)






end HodgeAtoms
