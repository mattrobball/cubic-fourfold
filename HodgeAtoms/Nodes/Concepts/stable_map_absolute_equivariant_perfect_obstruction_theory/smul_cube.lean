module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.transport
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

/-- Pointwise transport of the projection cube to the action cube using the
formula for the structure isomorphism of the translated object. -/
theorem smulIso_projectionCube
    {M B C : Type*} [Category* M] [Category* B] [Category* C]
    (g p : M ⥤ B) (q : C ⥤ B) (ψ : g ≅ p)
    {x y x' y' : M} {u v u' : C} {Z W : B}
    (s₀ : x = x') (s₁ : y = y') (v₀ : u = u') (v₁ : v = u')
    (t₀ : p.obj x' = Z) (t₁ : p.obj y' = Z)
    (e : g.obj x ⟶ q.obj u) (a : g.obj y ⟶ q.obj v)
    (w : q.obj u' ⟶ W) (E : Z ⟶ W)
    (h : p.obj y' = p.obj x) (r : v = u)
    (ha : eqToHom (congrArg g.obj s₁.symm) ≫ a ≫ eqToHom (congrArg q.obj r) =
      ψ.hom.app y' ≫ eqToHom h ≫ ψ.inv.app x ≫ e)
    (hp : g.map (eqToHom s₀) ≫ (ψ.hom.app x' ≫ eqToHom t₀) ≫ E =
      e ≫ q.map (eqToHom v₀) ≫ w) :
    g.map (eqToHom s₁) ≫ (ψ.hom.app y' ≫ eqToHom t₁) ≫ E =
      a ≫ q.map (eqToHom v₁) ≫ w := by
  subst x' y' u' v Z
  simp only [eqToHom_refl, g.map_id, q.map_id, Category.id_comp, Category.comp_id] at hp ha ⊢
  rw [ha]
  simp only [Category.assoc, ← hp, Iso.inv_hom_id_app_assoc]

end HodgeAtoms
