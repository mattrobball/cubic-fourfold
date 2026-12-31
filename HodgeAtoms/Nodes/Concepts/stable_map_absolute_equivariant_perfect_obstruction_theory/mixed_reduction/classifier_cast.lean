module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EqToHom
public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- Change representatives in the two equations for the action comparison.
The second formula conjugates by the same vertical identifications as those
used to transport the two sections. -/
theorem classifierTransport_congr {P M B Z G : Type*}
    [Category* M] [Category* B] [Category* Z] [Category* G]
    (p : P → M) (q : P → Z) (F R : M ⥤ B) (ψ : F ≅ R)
    (d : B ⥤ G) (r : Z ⥤ G) (w : ∀ a, r.obj (q a) ≅ d.obj (F.obj (p a)))
    {a b : P} {m : M} (l : p b ⟶ m) (f : q a ⟶ q b)
    (t : F.obj (p b) ≅ F.obj (p a))
    (ht : ∀ h : R.obj m = R.obj (p a),
      t.hom = F.map l ≫ ψ.hom.app m ≫ eqToHom h ≫ ψ.inv.app (p a))
    (hw : d.map t.inv = (w a).inv ≫ r.map f ≫ (w b).hom)
    {a' b' : P} (ha : a' = a) (hb : b' = b)
    {x y m' : M} (hx : x = p a') (hy : y = p b') (hm : m' = m)
    {u v : Z} (hu : u = q a') (hv : v = q b')
    (l' : y ⟶ m') (f' : u ⟶ v)
    (hl : l' = eqToHom (hy.trans (congrArg p hb)) ≫ l ≫ eqToHom hm.symm)
    (hf : f' ≫ eqToHom hv = eqToHom hu ≫ eqToHom (congrArg q ha) ≫
      f ≫ eqToHom (congrArg q hb.symm)) :
    let i := eqToIso (congrArg r.obj hu) ≪≫ w a' ≪≫
      eqToIso (congrArg (fun z => d.obj (F.obj z)) hx.symm)
    let j := eqToIso (congrArg r.obj hv) ≪≫ w b' ≪≫
      eqToIso (congrArg (fun z => d.obj (F.obj z)) hy.symm)
    ∃ t' : F.obj y ≅ F.obj x,
      (∀ h : R.obj m' = R.obj x,
        t'.hom = F.map l' ≫ ψ.hom.app m' ≫ eqToHom h ≫ ψ.inv.app x) ∧
      d.map t'.inv = i.inv ≫ r.map f' ≫ j.hom := by
  subst a' b' x y m' u v
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hl hf
  subst l' f'
  refine ⟨t, ht, ?_⟩
  simpa using hw

end HodgeAtoms.Stack
