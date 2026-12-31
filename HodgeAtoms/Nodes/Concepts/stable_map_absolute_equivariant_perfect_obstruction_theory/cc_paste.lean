module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.Category
import Mathlib.CategoryTheory.Functor.FullyFaithful
public noncomputable section
open CategoryTheory
namespace HodgeAtoms


/-- Reflect the termwise cocycle across natural comparisons, monic at the terminal vertex. -/
theorem cochainCocyclePaste
    {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
    (h : C ⥤ E) (H : D ⥤ F)
    {M Q B : C ⥤ D} {m q b : E ⥤ F}
    (eM : h ⋙ m ⟶ M ⋙ H) (eQ : h ⋙ q ⟶ Q ⋙ H) (eB : h ⋙ b ⟶ B ⋙ H)
    {U V : C} {u v : E} (ep : u ⟶ h.obj U) (ea : v ⟶ h.obj V)
    (x : V ⟶ U) (y : u ≅ v) (hy : y.inv ≫ ep = ea ≫ h.map x)
    (r : M.obj U ⟶ Q.obj U) (s : B.obj U ⟶ Q.obj V) (t : M.obj V ⟶ B.obj V)
    (R : m.obj u ≅ q.obj u) (S : q.obj v ≅ b.obj u) (T : b.obj v ≅ m.obj v)
    (hr : R.hom ≫ q.map ep ≫ eQ.app U = (m.map ep ≫ eM.app U) ≫ H.map r)
    (hs : S.inv ≫ q.map ea ≫ eQ.app V = (b.map ep ≫ eB.app U) ≫ H.map s)
    (ht : T.inv ≫ b.map ea ≫ eB.app V = (m.map ea ≫ eM.app V) ≫ H.map t)
    (hc : M.map x ≫ r = t ≫ B.map x ≫ s ≫ Q.map x)
    (hm : Mono (q.map ep ≫ eQ.app U)) :
    m.mapIso y = R ≪≫ q.mapIso y ≪≫ S ≪≫ b.mapIso y ≪≫ T := by
  have nat {L : C ⥤ D} {l : E ⥤ F} (e : h ⋙ l ⟶ L ⋙ H) :
      l.map y.inv ≫ l.map ep ≫ e.app U = (l.map ea ≫ e.app V) ≫ H.map (L.map x) := by
    rw [← Category.assoc, ← l.map_comp, hy, l.map_comp, Category.assoc, Category.assoc]
    exact congrArg (l.map ea ≫ ·) (e.naturality x)
  have cmp := congrArg H.map hc
  simp only [Functor.map_comp] at cmp
  apply Iso.ext_inv
  simp only [Iso.trans_inv, Functor.mapIso_inv]
  apply (cancel_mono R.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply (cancel_mono (q.map ep ≫ eQ.app U)).mp
  have nm := nat eM
  have nb := nat eB
  simp only [Category.assoc, hr, nat eQ, reassoc_of% nm, reassoc_of% hs, reassoc_of% nb,
    reassoc_of% ht, cmp]

end HodgeAtoms
