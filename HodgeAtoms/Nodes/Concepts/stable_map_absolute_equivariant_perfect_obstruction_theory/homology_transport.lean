module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.Category
import Mathlib.CategoryTheory.Functor.FullyFaithful
public section
open CategoryTheory
namespace HodgeAtoms

/-- Transport the cocycle by pasting three comparison squares and three naturality squares. -/
theorem actionCocycleHomologyTransport
    {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
    (h : C ⥤ E) (H : D ⥤ F)
    {M Q B : C ⥤ D} {m q b : E ⥤ F}
    (eM : h ⋙ m ≅ M ⋙ H) (eQ : h ⋙ q ≅ Q ⋙ H) (eB : h ⋙ b ≅ B ⋙ H)
    {U V : C} {u v : E} (ep : u ≅ h.obj U) (ea : v ≅ h.obj V)
    (x : U ≅ V)
    (r : M.obj U ≅ Q.obj U) (s : Q.obj V ≅ B.obj U) (t : B.obj V ≅ M.obj V)
    (R : m.obj u ⟶ q.obj u) (S : b.obj u ⟶ q.obj v) (T : m.obj v ⟶ b.obj v)
    (hr : R ≫ q.map ep.hom ≫ eQ.hom.app U =
      (m.map ep.hom ≫ eM.hom.app U) ≫ H.map r.hom)
    (hs : S ≫ q.map ea.hom ≫ eQ.hom.app V =
      (b.map ep.hom ≫ eB.hom.app U) ≫ H.map s.inv)
    (ht : T ≫ b.map ea.hom ≫ eB.hom.app V =
      (m.map ea.hom ≫ eM.hom.app V) ≫ H.map t.inv)
    (hc : M.mapIso x = r ≪≫ Q.mapIso x ≪≫ s ≪≫ B.mapIso x ≪≫ t) :
    let y := ep ≪≫ h.mapIso x ≪≫ ea.symm
    m.map y.inv ≫ R = T ≫ b.map y.inv ≫ S ≫ q.map y.inv := by
  intro y
  have nat {L : C ⥤ D} {l : E ⥤ F} (e : h ⋙ l ≅ L ⋙ H) :
      l.map y.inv ≫ l.map ep.hom ≫ e.hom.app U =
        (l.map ea.hom ≫ e.hom.app V) ≫ H.map (L.map x.inv) := by
    have a : y.inv ≫ ep.hom = ea.hom ≫ h.map x.inv := by simp [y]
    rw [← Category.assoc, ← l.map_comp, a, l.map_comp, Category.assoc, Category.assoc]
    exact congrArg (l.map ea.hom ≫ ·) (e.hom.naturality x.inv)
  have inv := congrArg Iso.inv hc
  simp only [Functor.mapIso_inv, Iso.trans_inv, Category.assoc] at inv
  have eq : M.map x.inv ≫ r.hom = t.inv ≫ B.map x.inv ≫ s.inv ≫ Q.map x.inv := by
    rw [inv]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have cmp := congrArg H.map eq
  simp only [Functor.map_comp] at cmp
  apply (cancel_mono (q.map ep.hom ≫ eQ.hom.app U)).mp
  have nm := nat eM
  have nb := nat eB
  simp only [Category.assoc, hr, nat eQ, reassoc_of% nm, reassoc_of% hs, reassoc_of% nb,
    reassoc_of% ht, cmp]

end HodgeAtoms
