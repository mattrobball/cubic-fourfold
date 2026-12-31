module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The forward component of a chart morphism is the forward modification component. -/
theorem EtaleSiteHom.alpha_hom_app {X : SchPseudofunctor.{u}}
    {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    {U V : AlgebraicSpaceEtaleObject X P} (f : EtaleSiteHom U V)
    (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T) :
    (f.α T x).hom = (f.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) := by
  rw [EtaleSiteHom.α.eq_def]
  erw [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]

/-- The inverse component of a chart morphism is the inverse modification component. -/
theorem EtaleSiteHom.alpha_inv_app {X : SchPseudofunctor.{u}}
    {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    {U V : AlgebraicSpaceEtaleObject X P} (f : EtaleSiteHom U V)
    (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T) :
    (f.α T x).inv = (f.iso.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) := by
  rw [EtaleSiteHom.α.eq_def]
  erw [Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]


end HodgeAtoms.Stack
