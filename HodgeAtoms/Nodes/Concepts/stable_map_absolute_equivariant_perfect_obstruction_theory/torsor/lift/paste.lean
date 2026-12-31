module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.NatIso

public section

open CategoryTheory

namespace HodgeAtoms

/-- A square of derived pullbacks commutes when its comparison with the square of termwise pullbacks
commutes on each face and the termwise square commutes. The comparison at the last vertex has to be
a monomorphism. -/
theorem derivedMarking_of_termwise {Z X P G R : Type*} [Category* Z] [Category* X] [Category* P]
    [Category* G] [Category* R] {q : Z ⥤ P} {p : X ⥤ P} {a b : P ⥤ R} {s m : X ⥤ G} {t : G ⥤ R}
    (θ : q ⋙ a ≅ q ⋙ b) (ca : p ⋙ a ≅ s ⋙ t) (cb : p ⋙ b ≅ m ⋙ t)
    {E : Z} {B K : X} (i : B ≅ K) (j : q.obj E ≅ p.obj B) (δ : s.obj K ⟶ m.obj K)
    {qE pB : P} {sB mB : G} {κq : q.obj E ⟶ qE} {κp : p.obj B ⟶ pB} {κs : s.obj B ⟶ sB}
    {κm : m.obj B ⟶ mB} {k : qE ⟶ pB} {l : sB ⟶ mB}
    {aqE apB bqE bpB tsB tmB : R} {κaq : a.obj qE ⟶ aqE} {κap : a.obj pB ⟶ apB}
    {κbq : b.obj qE ⟶ bqE} {κbp : b.obj pB ⟶ bpB} {κts : t.obj sB ⟶ tsB} {κtm : t.obj mB ⟶ tmB}
    {ak : aqE ⟶ apB} {bk : bqE ⟶ bpB} {tl : tsB ⟶ tmB} {θ' : aqE ⟶ bqE} {ca' : apB ⟶ tsB}
    {cb' : bpB ⟶ tmB}
    (hj : κq ≫ k = j.hom ≫ κp) (hl : s.map i.hom ≫ δ ≫ m.map i.inv ≫ κm = κs ≫ l)
    (hak : a.map k ≫ κap = κaq ≫ ak) (hbk : b.map k ≫ κbp = κbq ≫ bk)
    (htl : t.map l ≫ κtm = κts ≫ tl)
    (hθ : θ.hom.app E ≫ b.map κq ≫ κbq = a.map κq ≫ κaq ≫ θ')
    (hca : ca.hom.app B ≫ t.map κs ≫ κts = a.map κp ≫ κap ≫ ca')
    (hcb : cb.hom.app B ≫ t.map κm ≫ κtm = b.map κp ≫ κbp ≫ cb')
    (h : ak ≫ ca' ≫ tl = θ' ≫ bk ≫ cb') (hm : Mono (t.map κm ≫ κtm)) :
    (a.map (j.hom ≫ p.map i.hom) ≫ ca.hom.app K) ≫ t.map δ =
      θ.hom.app E ≫ b.map (j.hom ≫ p.map i.hom) ≫ cb.hom.app K := by
  have hsq : a.map j.hom ≫ ca.hom.app B ≫ t.map (s.map i.hom ≫ δ ≫ m.map i.inv) =
      θ.hom.app E ≫ b.map j.hom ≫ cb.hom.app B := by
    rw [← cancel_mono (t.map κm ≫ κtm)]
    have h₁ : t.map (s.map i.hom ≫ δ ≫ m.map i.inv) ≫ t.map κm ≫ κtm =
        t.map κs ≫ κts ≫ tl := by
      rw [← htl, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
      simp only [Category.assoc, hl]
    have h₂ : a.map j.hom ≫ a.map κp = a.map κq ≫ a.map k := by
      rw [← Functor.map_comp, ← Functor.map_comp, hj]
    have h₃ : b.map j.hom ≫ b.map κp = b.map κq ≫ b.map k := by
      rw [← Functor.map_comp, ← Functor.map_comp, hj]
    simp only [Category.assoc]
    rw [h₁, reassoc_of% hca, hcb, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% hak, reassoc_of% hbk,
      reassoc_of% hθ, h]
  have hca₁ : a.map (p.map i.hom) ≫ ca.hom.app K = ca.hom.app B ≫ t.map (s.map i.hom) :=
    ca.hom.naturality i.hom
  have hcb₁ : b.map (p.map i.hom) ≫ cb.hom.app K = cb.hom.app B ≫ t.map (m.map i.hom) :=
    cb.hom.naturality i.hom
  have hsq' := congrArg (· ≫ t.map (m.map i.hom)) hsq
  simp only [Category.assoc, Functor.map_comp] at hsq' ⊢
  have hi : t.map (m.map i.inv) ≫ t.map (m.map i.hom) = 𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, i.inv_hom_id, Functor.map_id, Functor.map_id]
  rw [reassoc_of% hca₁, hcb₁, ← hsq', hi, Category.comp_id]

end HodgeAtoms
