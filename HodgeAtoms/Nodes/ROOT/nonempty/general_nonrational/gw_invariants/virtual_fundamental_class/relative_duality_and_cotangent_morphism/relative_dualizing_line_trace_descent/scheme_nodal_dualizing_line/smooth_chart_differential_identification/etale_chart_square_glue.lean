module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- A chart square commutes after restriction if the two affine coordinate
formulas intertwine the determinant map and the map of differentials. -/
theorem etale_chart_square_glue {X Y Z : Scheme.{u}}
    (r : Y ⟶ X) (v : Z ⟶ Y) (w : Z ⟶ X) (h : w = v ≫ r)
    {M P : X.Modules} {N Q : Y.Modules}
    (θ : (Scheme.Modules.pullback r).obj M ≅ N)
    (δ : (Scheme.Modules.pullback r).obj P ≅ Q)
    (s : M ⟶ P) (t : N ⟶ Q)
    {D D' E E' : Z.Modules}
    (α : (Scheme.Modules.pullback w).obj M ≅ D)
    (β : (Scheme.Modules.pullback v).obj N ≅ D')
    (e : (Scheme.Modules.pullback w).obj P ≅ E)
    (e' : (Scheme.Modules.pullback v).obj Q ≅ E')
    (d : D ≅ D') (g : E ⟶ E') (a : D ⟶ E) (b : D' ⟶ E')
    (hθ : (Scheme.Modules.pullbackCongr h).app M ≪≫
        ((Scheme.Modules.pullbackComp v r).app M).symm ≪≫
        (Scheme.Modules.pullback v).mapIso θ = α ≪≫ d ≪≫ β.symm)
    (hδ : ((Scheme.Modules.pullbackCongr h).hom.app P ≫
        (Scheme.Modules.pullbackComp v r).inv.app P ≫
        (Scheme.Modules.pullback v).map δ.hom) ≫ e'.hom = e.hom ≫ g)
    (hs : (Scheme.Modules.pullback w).map s ≫ e.hom = α.hom ≫ a)
    (ht : (Scheme.Modules.pullback v).map t ≫ e'.hom = β.hom ≫ b)
    (hd : d.hom ≫ b = a ≫ g) :
    (Scheme.Modules.pullback v).map (θ.hom ≫ t) =
      (Scheme.Modules.pullback v).map ((Scheme.Modules.pullback r).map s ≫ δ.hom) := by
  let c := Scheme.Modules.pullbackCongr h ≪≫ (Scheme.Modules.pullbackComp v r).symm
  have hc : c.hom.app M ≫ (Scheme.Modules.pullback v).map
      ((Scheme.Modules.pullback r).map s) = (Scheme.Modules.pullback w).map s ≫ c.hom.app P :=
    (c.hom.naturality s).symm
  have hθ' : c.hom.app M ≫ (Scheme.Modules.pullback v).map θ.hom =
      α.hom ≫ d.hom ≫ β.inv := by
    simpa only [c, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
      NatTrans.comp_app, Functor.mapIso_hom, Category.assoc] using congrArg Iso.hom hθ
  have hδ' : c.hom.app P ≫ (Scheme.Modules.pullback v).map δ.hom ≫ e'.hom =
      e.hom ≫ g := by
    simpa only [c, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc] using hδ
  apply (cancel_epi (c.hom.app M)).mp
  apply (cancel_mono e'.hom).mp
  simp only [Functor.map_comp, Category.assoc]
  rw [ht, ← Category.assoc, hθ', Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, hd, ← Category.assoc, ← hs, Category.assoc, ← hδ',
    ← Category.assoc, ← hc, Category.assoc]

end HodgeAtoms
