module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.EqToHom

public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- In a square with faithful vertical projections, a bijection on base
arrows and lifting over identities suffice for a bijection on arrows,
provided the target object can be transported to the source fibre. -/
theorem bijective_of_vertical_lifts
    {C D M N : Type*} [Category C] [Category D] [Category M] [Category N]
    (p : C ⥤ M) (q : D ⥤ N) (r : C ⥤ D) (f : M ⥤ N)
    (θ : r ⋙ q ≅ p ⋙ f) (x y : C)
    (hp : Function.Injective (fun u : x ⟶ y => p.map u))
    (hq : Function.Injective (fun u : r.obj x ⟶ r.obj y => q.map u))
    (hf : Function.Bijective (fun u : p.obj x ⟶ p.obj y => f.map u))
    (move : ∀ u : p.obj x ⟶ p.obj y, ∃ (z : C) (h : p.obj x = p.obj z)
      (e : z ≅ y), eqToHom h ≫ p.map e.hom = u)
    (vert : ∀ (z : C) (h : p.obj x = p.obj z) (b : r.obj x ⟶ r.obj z),
      θ.inv.app x ≫ q.map b ≫ θ.hom.app z = f.map (eqToHom h) →
      ∃ a : x ⟶ z, p.map a = eqToHom h) :
    Function.Bijective (fun a : x ⟶ y => r.map a) := by
  have nat {s t : C} (a : s ⟶ t) :
      θ.inv.app s ≫ q.map (r.map a) ≫ θ.hom.app t = f.map (p.map a) :=
    NatIso.naturality_1 θ a
  constructor
  · intro a b h
    change r.map a = r.map b at h
    apply hp
    apply hf.1
    exact (nat a).symm.trans (by rw [h,nat])
  · intro b
    obtain ⟨u,hu⟩ := hf.2 (θ.inv.app x ≫ q.map b ≫ θ.hom.app y)
    change f.map u = _ at hu
    obtain ⟨z,h,e,he⟩ := move u
    have hv : θ.inv.app x ≫ q.map (b ≫ r.map e.inv) ≫ θ.hom.app z =
        f.map (eqToHom h) := by
      have hn : q.map (r.map e.inv) ≫ θ.hom.app z =
          θ.hom.app y ≫ f.map (p.map e.inv) := θ.hom.naturality e.inv
      rw [q.map_comp, Category.assoc, hn, ← Category.assoc (q.map b),
        ← Category.assoc, ← hu, ← he, ← f.map_comp, Category.assoc,
        ← p.map_comp, e.hom_inv_id, p.map_id, Category.comp_id]
    obtain ⟨a,ha⟩ := vert z h _ hv
    refine ⟨a ≫ e.hom,hq ?_⟩
    have hu' : θ.inv.app x ≫ q.map (r.map (a ≫ e.hom)) ≫ θ.hom.app y =
        θ.inv.app x ≫ q.map b ≫ θ.hom.app y := by
      rw [nat,p.map_comp,ha,he,hu]
    exact (cancel_mono (θ.hom.app y)).mp ((cancel_epi (θ.inv.app x)).mp hu')

end HodgeAtoms.Stack
