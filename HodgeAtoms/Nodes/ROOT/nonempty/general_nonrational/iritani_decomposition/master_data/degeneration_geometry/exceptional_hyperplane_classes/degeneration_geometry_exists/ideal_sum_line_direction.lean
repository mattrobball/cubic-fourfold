module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.ideal_sum

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency.types false in
/-- For a pair of ideals separated by two test schemes, the splitting over
their common subscheme can be chosen to realize a prescribed quotient line
on the second test scheme. -/
@[blueprint "ideal_sum_line_direction"]
theorem idealSumLineDirection {Y U V Z : Scheme}
    (A J K : Y.IdealSheafData) (hK : K = A ⊔ J)
    (g : U ⟶ Y) (u : Z ⟶ U) (h : V ⟶ Y) (v : Z ⟶ V) (f : Z ⟶ Y)
    (hg : f = u ≫ g) (hh : f = v ≫ h)
    (hA : Mono ((Scheme.Modules.pullback g).map A.sheafι)) (hJ0 : J.comap g = ⊥)
    (hJ : Mono ((Scheme.Modules.pullback h).map J.sheafι)) (hA0 : A.comap h = ⊥)
    {F O : Z.Modules} {M : V.Modules}
    (a : F ≅ (Scheme.Modules.pullback f).obj A.sheaf)
    (t : (Scheme.Modules.pullback h).obj J.sheaf ≅ M)
    (b : (Scheme.Modules.pullback v).obj M ≅ O) :
    ∃ (α : (Scheme.Modules.pullback f).obj K.toModules ≅ F ⊞ O)
      (φ : (Scheme.Modules.pullback h).obj K.toModules ⟶ M),
      Epi φ ∧ (Scheme.Modules.pullbackCongr hh).hom.app K.toModules ≫
        (Scheme.Modules.pullbackComp v h).inv.app K.toModules ≫
        (Scheme.Modules.pullback v).map φ ≫ b.hom = α.hom ≫ biprod.snd := by
  subst K
  subst hh
  let K := A ⊔ J
  let G := Scheme.Modules.pullback h
  let H := Scheme.Modules.pullback v
  let L := Scheme.Modules.pullback (v ≫ h)
  let d := Scheme.Modules.pullbackComp v h
  let e := b.symm ≪≫ H.mapIso t.symm ≪≫ d.app J.sheaf
  let c := L.mapIso (sheafToModulesIso K)
  let i := A.sheafHomOfLE (le_sup_left : A ≤ K)
  let j := J.sheafHomOfLE (le_sup_right : J ≤ K)
  let w := biprod.desc (a.hom ≫ L.map i ≫ c.hom) (e.hom ≫ L.map j ≫ c.hom)
  have : IsIso w := pullbackIdealSum_isIso A J g u h v (v ≫ h) hg rfl
    hA hJ0 hJ hA0 a e c
  obtain ⟨r, hj, hi⟩ := pullbackIdealSummand_separates J A K le_sup_right le_sup_left
    (sup_comm A J) h (𝟙 V) h (Category.id_comp _).symm hJ hA0
  change G.map j ≫ r = 𝟙 _ at hj
  change G.map i ≫ r = 0 at hi
  have : Epi (G.map j ≫ r) := by rw [hj]; infer_instance
  have : Epi r := epi_of_epi (G.map j) r
  let φ := G.map (sheafToModulesIso K).inv ≫ r ≫ t.hom
  refine ⟨(asIso w).symm, φ, by unfold φ; infer_instance, ?_⟩
  change 𝟙 _ ≫ d.inv.app K.toModules ≫ H.map φ ≫ b.hom = inv w ≫ biprod.snd
  rw [Category.id_comp]
  apply (cancel_epi w).mp
  rw [IsIso.hom_inv_id_assoc]
  have hred : c.hom ≫ d.inv.app K.toModules ≫ H.map φ ≫ b.hom =
      d.inv.app K.sheaf ≫ H.map r ≫ H.map t.hom ≫ b.hom := by
    change L.map (sheafToModulesIso K).hom ≫ _ = _
    rw [← Category.assoc, d.inv.naturality, Functor.comp_map]
    change d.inv.app K.sheaf ≫ H.map (G.map (sheafToModulesIso K).hom) ≫
      H.map φ ≫ b.hom = _
    rw [← Category.assoc (H.map _), ← H.map_comp]
    simp only [φ, Iso.hom_inv_id_map_assoc, Functor.map_comp, Category.assoc]
  apply biprod.hom_ext'
  · simp only [w, biprod.inl_desc_assoc, biprod.inl_snd, Category.assoc, hred]
    rw [← Category.assoc (L.map i), d.inv.naturality, Functor.comp_map, Category.assoc,
      ← Category.assoc (H.map (G.map i)), ← H.map_comp, hi, H.map_zero]
    simp
  · simp only [w, biprod.inr_desc_assoc, biprod.inr_snd, Category.assoc, hred]
    rw [← Category.assoc (L.map j), d.inv.naturality, Functor.comp_map, Category.assoc,
      ← Category.assoc (H.map (G.map j)), ← H.map_comp, hj, H.map_id, Category.id_comp]
    simp [e, Category.assoc]

end HodgeAtoms
