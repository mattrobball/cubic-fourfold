module

public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comm_iso
import all HodgeAtoms.Nodes.«def».stack_layer.space_rep_comm_iso

public section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- At a test map `x`, the forward component of `spaceRep_commIso` is the structure
isomorphism of the represented 2-fibre-product object, followed by `a` on the
identification of the second projection with `x ≫ h`. -/
theorem spaceRep_commIso_hom_app {X Y : StackInGroupoids.{u}}
    (pL : StackInGroupoids.Hom X Y) {U₀ U'₀ : Scheme.{u}}
    (a₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (R₀ : SpaceRep pL a₀) (e₀ : yoneda.obj U'₀ ≅ R₀.space)
    (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ U'₀) :
    ((spaceRep_commIso pL a₀ R₀ e₀).hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x⟩⟩ =
      ((R₀.equiv b).obj ⟨⟨e₀.hom.app b x⟩⟩).iso.hom ≫
        (a₀.app ⟨b⟩).toFunctor.map (eqToHom (pt_injective
          (congrArg (fun φ : yoneda.obj U'₀ ⟶ yoneda.obj U₀ => φ.app b x)
            (yoneda.map_preimage (e₀.hom ≫ R₀.toBase)).symm) :
          ((R₀.equiv b).obj ⟨⟨e₀.hom.app b x⟩⟩).snd =
            ⟨⟨x ≫ yoneda.preimage (e₀.hom ≫ R₀.toBase)⟩⟩)) := by
  rfl

end HodgeAtoms.Stack
