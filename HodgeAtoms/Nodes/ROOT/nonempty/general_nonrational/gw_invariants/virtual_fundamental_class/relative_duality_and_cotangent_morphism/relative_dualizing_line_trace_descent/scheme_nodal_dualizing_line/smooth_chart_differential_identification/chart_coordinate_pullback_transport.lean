module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- Transport a coordinate formula through a second pullback. The
intermediate identification of the output with a first exterior power
is cancelled before applying the base change formula for the coordinates. -/
theorem chart_coordinate_pullback_transport {X Y Z : Scheme.{u}}
    (v : Y ⟶ X) (ρ : Z ⟶ Y) {M P : X.Modules} (s : M ⟶ P)
    {D V Q : Y.Modules} {D' V' : Z.Modules}
    (β : (Scheme.Modules.pullback v).obj M ≅ D)
    (e : (Scheme.Modules.pullback v).obj P ≅ V)
    (i : Q ≅ V) (k : D ⟶ Q)
    (a : (Scheme.Modules.pullback ρ).obj D ≅ D')
    (b : (Scheme.Modules.pullback ρ).obj V ≅ V') (u : D' ⟶ V')
    (hs : (Scheme.Modules.pullback v).map s ≫ (e ≪≫ i.symm).hom = β.hom ≫ k)
    (hk : (Scheme.Modules.pullback ρ).map (k ≫ i.hom) ≫ b.hom = a.hom ≫ u) :
    let α := ((Scheme.Modules.pullbackComp ρ v).app M).symm ≪≫
      (Scheme.Modules.pullback ρ).mapIso β ≪≫ a
    let E := ((Scheme.Modules.pullbackComp ρ v).app P).symm ≪≫
      (Scheme.Modules.pullback ρ).mapIso e ≪≫ b
    (Scheme.Modules.pullback (ρ ≫ v)).map s ≫ E.hom = α.hom ≫ u := by
  intro α E
  have h : (Scheme.Modules.pullback v).map s ≫ e.hom = β.hom ≫ k ≫ i.hom := by
    simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id] using congrArg (fun f => f ≫ i.hom) hs
  have hn := (Scheme.Modules.pullbackComp ρ v).inv.naturality s
  simp only [Functor.comp_map] at hn
  simp only [E, α, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
    Category.assoc]
  rw [← Category.assoc, hn, Category.assoc,
    ← Category.assoc ((Scheme.Modules.pullback ρ).map _),
    ← Functor.map_comp, h, Functor.map_comp, Category.assoc, hk]

end HodgeAtoms
