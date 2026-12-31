module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.ideal_sum

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency.types false in
/-- The first projection in a normalized splitting over Z is induced by a
quotient on X when X kills the other ideal and preserves the first inclusion. -/
@[blueprint "HodgeAtoms.pullbackIdealSum_projection"]
theorem pullbackIdealSum_projection
    {Y X Z : Scheme} (A J : Y.IdealSheafData)
    (g : X ⟶ Y) (u : Z ⟶ X) (f : Z ⟶ Y) (hf : f = u ≫ g)
    (hm : Mono ((Scheme.Modules.pullback g).map A.sheafι)) (hz : J.comap g = ⊥)
    {I : X.Modules} {F O : Z.Modules}
    (t : (Scheme.Modules.pullback g).obj A.toModules ≅ I)
    (c : F ≅ (Scheme.Modules.pullback u).obj I)
    (eJ : (Scheme.Modules.pullback f).obj J.toModules ≅ O)
    (Ψ : (Scheme.Modules.pullback f).obj (A ⊔ J).toModules ≅ F ⊞ O) :
    let i := (sheafToModulesIso A).inv ≫ A.sheafHomOfLE le_sup_left ≫
      (sheafToModulesIso (A ⊔ J)).hom
    let j := (sheafToModulesIso J).inv ≫ J.sheafHomOfLE le_sup_right ≫
      (sheafToModulesIso (A ⊔ J)).hom
    biprod.inl ≫ Ψ.inv = c.hom ≫ (Scheme.Modules.pullback u).map t.inv ≫
      (Scheme.Modules.pullback u).map ((Scheme.Modules.pullback g).map i) ≫
      (Scheme.Modules.pullbackComp u g).hom.app (A ⊔ J).toModules ≫
      (Scheme.Modules.pullbackCongr hf).inv.app (A ⊔ J).toModules →
    biprod.inr ≫ Ψ.inv = eJ.inv ≫ (Scheme.Modules.pullback f).map j →
    ∃ φ : (Scheme.Modules.pullback g).obj (A ⊔ J).toModules ⟶ I,
      Epi φ ∧ (Scheme.Modules.pullbackCongr hf).hom.app (A ⊔ J).toModules ≫
        (Scheme.Modules.pullbackComp u g).inv.app (A ⊔ J).toModules ≫
        (Scheme.Modules.pullback u).map φ ≫ c.inv = Ψ.hom ≫ biprod.fst := by
  intro i j hi hj
  subst f
  let G := Scheme.Modules.pullback g
  let H := Scheme.Modules.pullback u
  let K := A ⊔ J
  obtain ⟨r, ha, hb⟩ := pullbackIdealSummand_separates A J K le_sup_left le_sup_right
    rfl g (𝟙 X) g (Category.id_comp _).symm hm hz
  let φ := G.map (sheafToModulesIso K).inv ≫ r ≫ G.map (sheafToModulesIso A).hom ≫ t.hom
  have hleft : G.map i ≫ φ = t.hom := by
    simp only [i, φ, K, Functor.map_comp, Category.assoc, Iso.hom_inv_id_map_assoc]
    rw [← Category.assoc _ r, ha, Category.id_comp, Iso.inv_hom_id_map_assoc]
  have hright : G.map j ≫ φ = 0 := by
    simp only [j, φ, K, Functor.map_comp, Category.assoc, Iso.hom_inv_id_map_assoc]
    rw [← Category.assoc _ r, hb, zero_comp, comp_zero]
  have : Epi (G.map i ≫ φ) := by rw [hleft]; infer_instance
  refine ⟨φ, epi_of_epi (G.map i) φ, ?_⟩
  apply (cancel_epi Ψ.inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply biprod.hom_ext'
  · rw [← Category.assoc biprod.inl Ψ.inv, hi, biprod.inl_fst]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc]
    rw [← Category.assoc (H.map (G.map i)), ← H.map_comp, hleft,
      ← Category.assoc (H.map t.inv), ← H.map_comp, Iso.inv_hom_id, H.map_id,
      Category.id_comp, Iso.hom_inv_id]
  · rw [← Category.assoc biprod.inr Ψ.inv, hj, biprod.inr_fst]
    let d := Scheme.Modules.pullbackComp u g
    change (eJ.inv ≫ (Scheme.Modules.pullback (u ≫ g)).map j) ≫
      𝟙 _ ≫ d.inv.app K.toModules ≫ H.map φ ≫ c.inv = 0
    rw [Category.id_comp, Category.assoc, ← Category.assoc _ (d.inv.app _),
      d.inv.naturality, Functor.comp_map, Category.assoc,
      ← Category.assoc (H.map (G.map j)), ← H.map_comp, hright, H.map_zero,
      zero_comp, comp_zero, comp_zero]

end HodgeAtoms
