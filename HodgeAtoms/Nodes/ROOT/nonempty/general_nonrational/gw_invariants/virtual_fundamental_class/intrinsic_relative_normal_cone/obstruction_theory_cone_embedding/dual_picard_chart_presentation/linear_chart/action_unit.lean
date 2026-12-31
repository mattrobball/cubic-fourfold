module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.EpiMono
public import Mathlib.Algebra.Group.Monoid

public section

open CategoryTheory
namespace HodgeAtoms.Cones

/-- An invertible comparison preserving multiplication preserves units by
the two inner unit triangles and faithfulness of the action of one. -/
theorem scalarUnitOfMultiplication {R : Type*} [Monoid R]
    {C D : Type*} [Category C] [Category D]
    (M : R → C ⥤ C) (N : R → D ⥤ D) (F : C ⥤ D)
    (u : 𝟭 C ≅ M 1) (v : 𝟭 D ≅ N 1)
    (a : ∀ s t, M (s * t) ≅ M t ⋙ M s) (b : ∀ s t, N (s * t) ≅ N t ⋙ N s)
    (e : ∀ s, M s ⋙ F ≅ F ⋙ N s)
    (ha : ∀ z, (a 1 1).hom.app z ≫ (M 1).map (u.inv.app z) =
      eqToHom (congrArg (fun c => (M c).obj z) (mul_one (1 : R))))
    (hb : ∀ z, (b 1 1).hom.app z ≫ (N 1).map (v.inv.app z) =
      eqToHom (congrArg (fun c => (N c).obj z) (mul_one (1 : R))))
    (mul : ∀ s t z, (e (s * t)).hom.app z ≫ (b s t).hom.app (F.obj z) =
      F.map ((a s t).hom.app z) ≫ (e s).hom.app ((M t).obj z) ≫ (N s).map ((e t).hom.app z))
    (z : C) : F.map (u.hom.app z) ≫ (e 1).hom.app z = v.hom.app (F.obj z) := by
  have move {s t : R} (h : s = t) :
      (e s).hom.app z ≫ eqToHom (congrArg (fun c => (N c).obj (F.obj z)) h) =
        F.map (eqToHom (congrArg (fun c => (M c).obj z) h)) ≫ (e t).hom.app z := by
    subst t
    simp
  have : (N 1).Faithful := Functor.Faithful.of_iso v
  have h : (e 1).hom.app z ≫ v.inv.app (F.obj z) = F.map (u.inv.app z) := by
    apply (N 1).map_injective
    apply (cancel_epi ((e 1).hom.app ((M 1).obj z))).mp
    apply (cancel_epi (F.map ((a 1 1).hom.app z))).mp
    have nat := (e 1).hom.naturality (u.inv.app z)
    change F.map ((M 1).map (u.inv.app z)) ≫ (e 1).hom.app z =
      (e 1).hom.app ((M 1).obj z) ≫ (N 1).map (F.map (u.inv.app z)) at nat
    have hh := congrArg (fun f => f ≫ (N 1).map (v.inv.app (F.obj z))) (mul 1 1 z)
    simp only [Category.assoc, hb] at hh
    rw [Functor.map_comp, ← hh, move (mul_one (1 : R)), ← ha, Functor.map_comp, Category.assoc, nat]
  apply (cancel_mono (v.inv.app (F.obj z))).mp
  rw [Category.assoc, h, ← Functor.map_comp, Iso.hom_inv_id_app, Functor.map_id,
    Iso.hom_inv_id_app]
  rfl

end HodgeAtoms.Cones
