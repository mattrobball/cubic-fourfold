module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Stack.transport

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The object that the transported representation `spaceRep_transport ρ σ hk R` attaches to a
point `x` over `b` has the same components as the one `R` attaches to `x`, and its structure
isomorphism is `ρ_b⁻¹`, then `k_b` applied to that of `R`, then `σ_b`. -/
@[blueprint "space_rep_transport_equiv_obj_iso_hom"]
theorem spaceRep_transport_equiv_obj_iso_hom {A G G' : SchPseudofunctor.{u}} {T : Scheme.{u}}
    {f : A ⟶ G} {t : (schemeStack T).toSchPseudofunctor ⟶ G} {k : G ⟶ G'}
    {f' : A ⟶ G'} {t' : (schemeStack T).toSchPseudofunctor ⟶ G'}
    (ρ : f ≫ k ≅ f') (σ : t ≫ k ≅ t')
    (hk : ∀ b : Scheme.{u}ᵒᵖ, (k.app ⟨b⟩).toFunctor.FullyFaithful)
    (R : SpaceRep f t) (b : Scheme.{u}ᵒᵖ)
    (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩) :
    (((spaceRep_transport ρ σ hk R).equiv b).obj x).iso.hom =
      (ρ.inv.as.app ⟨b⟩).toNatTrans.app ((R.equiv b).obj x).fst ≫
        (k.app ⟨b⟩).toFunctor.map ((R.equiv b).obj x).iso.hom ≫
        (σ.hom.as.app ⟨b⟩).toNatTrans.app ((R.equiv b).obj x).snd := by
  have h := transportMap_obj_iso_hom
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ρ ⟨b⟩))
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp σ ⟨b⟩)) ((R.equiv b).obj x)
  refine h.trans ?_
  change (Pseudofunctor.StrongTrans.isoApp ρ ⟨b⟩).inv.toNatTrans.app _ ≫
      (k.app ⟨b⟩).toFunctor.map _ ≫
      (Pseudofunctor.StrongTrans.isoApp σ ⟨b⟩).hom.toNatTrans.app _ = _
  rw [Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv]
  rfl

end HodgeAtoms.Stack
