module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.dualityTargetTransport.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square.api

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace HodgeAtoms

universe v w

/-- Cancel a pair of inverse precomposition maps on the right of the naturality equation
for `etaleNodalTraceDuality`. -/
theorem eq_of_map_pre_cancel {C : Type v} [Category C] {D : Type w} [Category D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalClosed C] [MonoidalClosed D]
    (F : C ⥤ D) {X Y : C} (e : X ≅ Y) (H : C) (U : D)
    (trX : F.obj ((ihom X).obj (𝟙_ C) ⊗ H) ⟶ (ihom (F.obj X)).obj U)
    (trY : F.obj ((ihom Y).obj (𝟙_ C) ⊗ H) ⟶ (ihom (F.obj Y)).obj U)
    (h : F.map ((MonoidalClosed.pre e.inv).app (𝟙_ C) ▷ H) ≫ trY =
      trX ≫ (MonoidalClosed.pre (F.map e.inv)).app U) :
    trX = F.map ((MonoidalClosed.pre e.inv).app (𝟙_ C) ▷ H) ≫ trY ≫
      (MonoidalClosed.pre (F.map e.hom)).app U := by
  have hpre : MonoidalClosed.pre (F.map e.inv) ≫
      MonoidalClosed.pre (F.map e.hom) = 𝟙 (ihom (F.obj X)) := by
    rw [← MonoidalClosed.pre_map, ← F.map_comp, e.hom_inv_id, F.map_id,
      MonoidalClosed.pre_id]
  have hcancel : (MonoidalClosed.pre (F.map e.inv)).app U ≫
      (MonoidalClosed.pre (F.map e.hom)).app U = 𝟙 ((ihom (F.obj X)).obj U) := by
    rw [← NatTrans.comp_app, hpre, NatTrans.id_app]
  calc trX = trX ≫ 𝟙 _ := (Category.comp_id trX).symm
    _ = trX ≫ ((MonoidalClosed.pre (F.map e.inv)).app U ≫
          (MonoidalClosed.pre (F.map e.hom)).app U) := by rw [← hcancel]
    _ = (trX ≫ (MonoidalClosed.pre (F.map e.inv)).app U) ≫
          (MonoidalClosed.pre (F.map e.hom)).app U := (Category.assoc _ _ _).symm
    _ = (F.map ((MonoidalClosed.pre e.inv).app (𝟙_ C) ▷ H) ≫ trY) ≫
          (MonoidalClosed.pre (F.map e.hom)).app U := by rw [← h]
    _ = F.map ((MonoidalClosed.pre e.inv).app (𝟙_ C) ▷ H) ≫ trY ≫
          (MonoidalClosed.pre (F.map e.hom)).app U := Category.assoc _ _ _

/-- The duality-target transport based on the identity isomorphism is the transport based on
any isomorphism after precomposing with the inverse precomposition map. -/
theorem dualityTargetTransport_refl_comp {C : Type v} [Category C] {D : Type w} [Category D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalClosed C] [MonoidalClosed D]
    (K : C ⥤ D) [K.Monoidal] {A : C} {A' : D} (e : K.obj A ≅ A') :
    dualityTargetTransport K (Iso.refl (K.obj A)) (Functor.OplaxMonoidal.η K) ≫
      (MonoidalClosed.pre e.inv).app (𝟙_ D) =
    dualityTargetTransport K e (Functor.OplaxMonoidal.η K) := by
  rw [dualityTargetTransport_def, dualityTargetTransport_def]
  simp only [Iso.refl_inv, MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id,
    Category.assoc]

/-- The dual-tensor transport based on the identity isomorphism equals the transport based
on any isomorphism after precomposing with the inverse precomposition map on the target. -/
theorem dualTensorTransport_refl_comp {C : Type v} [Category C] {D : Type w} [Category D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalClosed C] [MonoidalClosed D]
    (K : C ⥤ D) [K.Monoidal] {A H : C} {A' H' : D}
    (e : K.obj A ≅ A') (h : K.obj H ⟶ H') :
    dualTensorTransport K (Iso.refl (K.obj A)) h ≫
      (((MonoidalClosed.pre e.inv).app (𝟙_ D)) ▷ H') =
    dualTensorTransport K e h := by
  have hinner :
      (dualityTargetTransport K (Iso.refl (K.obj A))
          (Functor.OplaxMonoidal.η K) ⊗ₘ h) ≫
        (((MonoidalClosed.pre e.inv).app (𝟙_ D)) ▷ H') =
      dualityTargetTransport K e (Functor.OplaxMonoidal.η K) ⊗ₘ h := by
    rw [← tensorHom_id ((MonoidalClosed.pre e.inv).app (𝟙_ D)) H']
    rw [tensorHom_comp_tensorHom]
    rw [Category.comp_id, dualityTargetTransport_refl_comp K e]
  rw [dualTensorTransport_def, dualTensorTransport_def]
  rw [Category.assoc, hinner]

/-- Precomposition on internal Homs composed with the flipped internal-Hom map of an
opposite morphism is the flipped internal-Hom map of the composed morphism. -/
theorem pre_app_internalHom_flip_map {C : Type v} [Category C]
    [MonoidalCategory C] [MonoidalClosed C] {X Y Z : C}
    (f : Y ⟶ Z) (g : X ⟶ Y) (U : C) :
    (MonoidalClosed.pre f).app U ≫
      (MonoidalClosed.internalHom.flip.obj U).map (Quiver.Hom.op g) =
    (MonoidalClosed.internalHom.flip.obj U).map (Quiver.Hom.op (g ≫ f)) := by
  have hpre : MonoidalClosed.pre (g ≫ f) =
      MonoidalClosed.pre f ≫ MonoidalClosed.pre g :=
    MonoidalClosed.pre_map g f
  simp only [Functor.flip_obj_map, MonoidalClosed.internalHom_map, Quiver.Hom.unop_op,
    hpre, NatTrans.comp_app]
  rfl

/-- Pure associativity assembly of the last-clause identity from the naturality,
transport, and internal-Hom combination equations. -/
theorem assembly_final {C : Type v} [Category C]
    {a b c d e f g : C}
    (N : a ⟶ b) (mapD : b ⟶ c) (mapX : c ⟶ d) (mapDb : b ⟶ d)
    (TrK : c ⟶ f) (TrA' : d ⟶ e) (Q : e ⟶ f)
    (PmapB' : f ⟶ g) (PmapB : f ⟶ g) (PmapBF : e ⟶ g)
    (hPrefl : PmapB' = PmapB)
    (hNorm : TrK = mapX ≫ TrA' ≫ Q)
    (hMap : mapD ≫ mapX = mapDb)
    (hComb : Q ≫ PmapB = PmapBF) :
    (N ≫ mapD) ≫ (TrK ≫ PmapB') =
      (N ≫ mapDb) ≫ (TrA' ≫ PmapBF) := by
  rw [hPrefl, hNorm]
  calc (N ≫ mapD) ≫ ((mapX ≫ (TrA' ≫ Q)) ≫ PmapB)
      = ((N ≫ mapD) ≫ (mapX ≫ (TrA' ≫ Q))) ≫ PmapB := by
        rw [← Category.assoc]
    _ = (((N ≫ mapD) ≫ mapX) ≫ (TrA' ≫ Q)) ≫ PmapB := by
        rw [← Category.assoc]
    _ = ((N ≫ (mapD ≫ mapX)) ≫ (TrA' ≫ Q)) ≫ PmapB := by
        rw [Category.assoc N mapD mapX]
    _ = ((N ≫ mapDb) ≫ (TrA' ≫ Q)) ≫ PmapB := by
        rw [hMap]
    _ = (N ≫ mapDb) ≫ ((TrA' ≫ Q) ≫ PmapB) := by
        rw [Category.assoc]
    _ = (N ≫ mapDb) ≫ (TrA' ≫ PmapBF) := by
        rw [Category.assoc TrA' Q PmapB, hComb]

end HodgeAtoms
