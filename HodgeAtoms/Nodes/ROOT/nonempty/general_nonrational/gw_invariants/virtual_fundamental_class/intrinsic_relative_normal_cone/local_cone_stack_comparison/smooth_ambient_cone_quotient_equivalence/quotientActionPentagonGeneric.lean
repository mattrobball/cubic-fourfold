module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionChain

public section

open CategoryTheory

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

/-- The associativity pentagon on variables: given the components of the four associativity
isomorphisms `α1 .. α4` at `F x` (and of `α4` at `F (Qt x)`) in chain form, the action of `Mr` on a
map out of `F (Qst x)` through `σr`, the pentagon on the `Q` side, and the transport along `hE`
through `σ`, the pentagon holds at `F x`. -/
lemma pentagon_generic {C D : Type*} [Category C] [Category D] (F : D ⥤ C)
    (Mr Ms Mt Mst Mrs Mrst Mrst' : C ⥤ C) (Qr Qs Qt Qst Qrs Qrst Qrst' : D ⥤ D)
    (α1 : Mrst ≅ Mst ⋙ Mr) (α2 : Mst ≅ Mt ⋙ Ms) (α3 : Mrst' ≅ Mt ⋙ Mrs) (α4 : Mrs ≅ Ms ⋙ Mr)
    (μ1 : Qrst ≅ Qst ⋙ Qr) (μ2 : Qst ≅ Qt ⋙ Qs) (μ3 : Qrst' ≅ Qt ⋙ Qrs) (μ4 : Qrs ≅ Qs ⋙ Qr)
    (σr : ∀ y, Mr.obj (F.obj y) ≅ F.obj (Qr.obj y)) (σs : ∀ y, Ms.obj (F.obj y) ≅ F.obj (Qs.obj y))
    (σt : ∀ y, Mt.obj (F.obj y) ≅ F.obj (Qt.obj y)) (σst : ∀ y, Mst.obj (F.obj y) ≅ F.obj (Qst.obj y))
    (σrs : ∀ y, Mrs.obj (F.obj y) ≅ F.obj (Qrs.obj y))
    (σrst : ∀ y, Mrst.obj (F.obj y) ≅ F.obj (Qrst.obj y))
    (σrst' : ∀ y, Mrst'.obj (F.obj y) ≅ F.obj (Qrst'.obj y)) (x : D)
    (hE : Mrst.obj (F.obj x) = Mrst'.obj (F.obj x)) (hQ : Qrst.obj x = Qrst'.obj x)
    (h1 : α1.hom.app (F.obj x) = (σrst x).hom ≫ F.map (nestedApp μ1 x).hom ≫ (σr (Qst.obj x)).inv ≫
      Mr.map (σst x).inv ≫ (compObjIso Mst Mr (F.obj x)).hom)
    (h2 : α2.hom.app (F.obj x) = (σst x).hom ≫ F.map (nestedApp μ2 x).hom ≫ (σs (Qt.obj x)).inv ≫
      Ms.map (σt x).inv ≫ (compObjIso Mt Ms (F.obj x)).hom)
    (h3 : α3.hom.app (F.obj x) = (σrst' x).hom ≫ F.map (nestedApp μ3 x).hom ≫ (σrs (Qt.obj x)).inv ≫
      Mrs.map (σt x).inv ≫ (compObjIso Mt Mrs (F.obj x)).hom)
    (h4 : α4.hom.app (F.obj (Qt.obj x)) = (σrs (Qt.obj x)).hom ≫ F.map (nestedApp μ4 (Qt.obj x)).hom ≫
      (σr (Qs.obj (Qt.obj x))).inv ≫ Mr.map (σs (Qt.obj x)).inv ≫
      (compObjIso Ms Mr (F.obj (Qt.obj x))).hom)
    (hmap : Mr.map (F.map (nestedApp μ2 x).hom) = (σr (Qst.obj x)).hom ≫
      F.map (Qr.map (nestedApp μ2 x).hom) ≫ (σr (Qs.obj (Qt.obj x))).inv)
    (hq : (nestedApp μ1 x).hom ≫ Qr.map (nestedApp μ2 x).hom =
      eqToHom hQ ≫ (nestedApp μ3 x).hom ≫ (nestedApp μ4 (Qt.obj x)).hom)
    (he : eqToHom hE = (σrst x).hom ≫ F.map (eqToHom hQ) ≫ (σrst' x).inv) :
    α1.hom.app (F.obj x) ≫ Mr.map (α2.hom.app (F.obj x)) =
      eqToHom hE ≫ α3.hom.app (F.obj x) ≫ α4.hom.app (Mt.obj (F.obj x)) := by
  have hn := α4.hom.naturality (σt x).inv
  rw [h1, h2, h3, he]
  simp only [Category.assoc]
  rw [compObjIso_hom_comp, compObjIso_hom_comp, hn, h4, Iso.inv_hom_id_assoc]
  simp only [Category.assoc, Functor.comp_map, compObjIso_hom_comp, Functor.map_comp,
    map_compObjIso_hom, Category.comp_id]
  rw [← Functor.map_comp_assoc Mr (σst x).inv (σst x).hom, Iso.inv_hom_id, Functor.map_id,
    Category.id_comp, hmap]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← F.map_comp_assoc, hq]
  simp only [Functor.map_comp, Category.assoc]

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
