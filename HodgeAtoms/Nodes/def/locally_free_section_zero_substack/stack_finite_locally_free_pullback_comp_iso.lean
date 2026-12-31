module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The canonical isomorphism `(f^* (g^* F)).carrier ≅ ((f ≫ g)^* F).carrier` on the big fppf site
of `W`, whose component at every test-scheme object `w` is the identity on sections of `F` at
`g(f(w))`. -/
@[blueprint "stack_finite_locally_free_pullback_comp_iso"]
def stackFiniteLocallyFree_pullbackCompIso {W Z Y : StackInGroupoids.{u}}
    (f : W ⟶ Z) (g : Z ⟶ Y)
    (F : StackFiniteLocallyFreeModule Y) :
    (stackFiniteLocallyFree_pullback f (stackFiniteLocallyFree_pullback g F)).carrier ≅
      (stackFiniteLocallyFree_pullback (f ≫ g) F).carrier :=
  let isoP :
      (stackFiniteLocallyFree_pullback f (stackFiniteLocallyFree_pullback g F)).carrier.val ≅
        (stackFiniteLocallyFree_pullback (f ≫ g) F).carrier.val :=
    PresheafOfModules.isoMk
      (fun _ => Iso.refl _)
      (fun {w w'} k => by
        have hk : (Pseudofunctor.CoGrothendieck.map g).map
              ((Pseudofunctor.CoGrothendieck.map f).map k.unop) =
            (Pseudofunctor.CoGrothendieck.map (f ≫ g)).map k.unop := by
          have h := Functor.congr_hom (Pseudofunctor.CoGrothendieck.map_comp_eq f g).symm k.unop
          change (Pseudofunctor.CoGrothendieck.map g).map
                ((Pseudofunctor.CoGrothendieck.map f).map k.unop) =
              eqToHom rfl ≫
                (Pseudofunctor.CoGrothendieck.map (f ≫ g)).map k.unop ≫ eqToHom rfl at h
          simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using h
        apply ModuleCat.hom_ext
        ext x
        exact congrArg (fun m => F.carrier.val.presheaf.map m.op x) hk)
  { hom := ⟨isoP.hom⟩
    inv := ⟨isoP.inv⟩
    hom_inv_id := SheafOfModules.hom_ext isoP.hom_inv_id
    inv_hom_id := SheafOfModules.hom_ext isoP.inv_hom_id }

end HodgeAtoms.Stack
