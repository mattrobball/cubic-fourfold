module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.Monoidal
public import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.FlasqueQuasiIso

/-!
# Tensoring a mapping cone

For a morphism `f : P ⟶ Q` of cochain complexes, the direct-sum total tensor of the mapping
cone of `f` with `G` is isomorphic to the mapping cone of `f ⊗ 𝟙 G`, so `f ⊗ 𝟙 G` is a
quasi-isomorphism exactly when that total tensor is acyclic.
-/

public section

open CategoryTheory Category Limits MonoidalCategory HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

section Generic

open CochainComplex

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [Preadditive C₁] [HasBinaryBiproducts C₁] [Preadditive C₂] [Preadditive D]
  [HasBinaryBiproducts D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]



end Generic

namespace SheafOfModules

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

/-- For cochain complexes `P`, `Q`, `G` of sheaves of `R`-modules and `f : P ⟶ Q`, the
morphism `f ⊗ 𝟙 G` of direct-sum total tensors is a quasi-isomorphism if and only if the
total tensor of the mapping cone of `f` with `G` is acyclic. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions.tensor_quasi_iso.cone_tensor_quasi_iso"]
theorem quasiIso_tensorHom_id_iff_acyclic_tensorObj_mappingCone
    {P Q : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ} (f : P ⟶ Q)
    (G : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) :
    haveI : HasTensor P G := by
      intro j
      infer_instance
    haveI : HasTensor Q G := by
      intro j
      infer_instance
    haveI : HasTensor (CochainComplex.mappingCone f) G := by
      intro j
      infer_instance
    QuasiIso (HomologicalComplex.tensorHom f (𝟙 G)) ↔
      (HomologicalComplex.tensorObj (CochainComplex.mappingCone f) G).Acyclic := by
  have h_iso {C₁ C₂ D : Type (u + 1)}
      [Category.{u, u + 1} C₁] [Category.{u, u + 1} C₂] [Category.{u, u + 1} D]
      [Preadditive C₁] [HasBinaryBiproducts C₁] [Preadditive C₂] [Preadditive D]
      [HasBinaryBiproducts D]
      (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
      {P Q : CochainComplex C₁ ℤ} (f : P ⟶ Q)
      (G : CochainComplex C₂ ℤ) [HasMapBifunctor P G F (ComplexShape.up ℤ)]
      [HasMapBifunctor Q G F (ComplexShape.up ℤ)]
      [HasMapBifunctor (CochainComplex.mappingCone f) G F (ComplexShape.up ℤ)] :
      Nonempty (mapBifunctor (CochainComplex.mappingCone f) G F (ComplexShape.up ℤ) ≅
        CochainComplex.mappingCone (mapBifunctorMap f (𝟙 G) F (ComplexShape.up ℤ))) := by
    have hπ_up (p q : ℤ) :
        ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⟨p, q⟩ =
          p + q :=
      rfl

    have hπ_up_eq {p q n p' q' n' : ℤ}
        (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⟨p, q⟩ = n)
        (h' : p' + q' - n' = p + q - n) :
        ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⟨p', q'⟩ = n' := by
      rw [hπ_up] at h ⊢
      lia

    have hι_mapBifunctor_d_up (K : CochainComplex C₁ ℤ) (G : CochainComplex C₂ ℤ)
        [HasMapBifunctor K G F (ComplexShape.up ℤ)] (p q n : ℤ)
        (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⟨p, q⟩ = n)
        (p' q' n' : ℤ) (hp : p + 1 = p') (hq : q + 1 = q')
        (h₁ : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⟨p', q⟩ = n')
        (h₂ : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⟨p, q'⟩ = n') :
        ιMapBifunctor K G F _ p q n h ≫ (mapBifunctor K G F (ComplexShape.up ℤ)).d n n' =
          (F.map (K.d p p')).app (G.X q) ≫ ιMapBifunctor K G F _ p' q n' h₁ +
            p.negOnePow • ((F.obj (K.X p)).map (G.d q q') ≫ ιMapBifunctor K G F _ p q' n' h₂) := by
      rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂,
        mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel p p' from hp) _ _ h₁,
        mapBifunctor.d₂_eq _ _ _ _ _ (show (ComplexShape.up ℤ).Rel q q' from hq) _ h₂]
      simp


    set g := mapBifunctorMap f (𝟙 G) F (ComplexShape.up ℤ) with hg
    let hom : ∀ n, (mapBifunctor (CochainComplex.mappingCone f) G F (ComplexShape.up ℤ)).X n ⟶
        (CochainComplex.mappingCone g).X n := fun n => mapBifunctorDesc (fun p q h =>
      (F.map ((CochainComplex.mappingCone.fst f).1.v p (p + 1) rfl)).app (G.X q) ≫
          ιMapBifunctor P G F _ (p + 1) q (n + 1) (by rw [hπ_up] at h ⊢; lia) ≫
            (CochainComplex.mappingCone.inl g).v (n + 1) n (by lia) +
        (F.map ((CochainComplex.mappingCone.snd f).v p p (add_zero p))).app (G.X q) ≫
          ιMapBifunctor Q G F _ p q n h ≫ (CochainComplex.mappingCone.inr g).f n)
    let inv : ∀ n, (CochainComplex.mappingCone g).X n ⟶
        (mapBifunctor (CochainComplex.mappingCone f) G F (ComplexShape.up ℤ)).X n := fun n =>
      (CochainComplex.mappingCone.fst g).1.v n (n + 1) rfl ≫ mapBifunctorDesc (fun p q h =>
          (F.map ((CochainComplex.mappingCone.inl f).v p (p - 1) (by lia))).app (G.X q) ≫
            ιMapBifunctor (CochainComplex.mappingCone f) G F _ (p - 1) q n (by rw [hπ_up] at h ⊢; lia)) +
        (CochainComplex.mappingCone.snd g).v n n (add_zero n) ≫ mapBifunctorDesc (fun p q h =>
          (F.map ((CochainComplex.mappingCone.inr f).f p)).app (G.X q) ≫
            ιMapBifunctor (CochainComplex.mappingCone f) G F _ p q n h)
    have hι_hom : ∀ (n p q : ℤ) (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) ⟨p, q⟩ = n) (a b : ℤ) (ha : p + 1 = a) (hb : n + 1 = b)
        (h' : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⟨a, q⟩ = b),
        ιMapBifunctor (CochainComplex.mappingCone f) G F _ p q n h ≫ hom n =
          (F.map ((CochainComplex.mappingCone.fst f).1.v p a ha)).app (G.X q) ≫
            ιMapBifunctor P G F _ a q b h' ≫ (CochainComplex.mappingCone.inl g).v b n (by lia) +
          (F.map ((CochainComplex.mappingCone.snd f).v p p (add_zero p))).app (G.X q) ≫
            ιMapBifunctor Q G F _ p q n h ≫ (CochainComplex.mappingCone.inr g).f n := by
      rintro n p q h a b rfl rfl h'
      exact ι_mapBifunctorDesc _ _ _ _
    have hι_inl_inv : ∀ (n p q : ℤ) (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) ⟨p, q⟩ = n + 1) (a : ℤ) (ha : a + 1 = p)
        (h' : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⟨a, q⟩ = n),
        ιMapBifunctor P G F _ p q (n + 1) h ≫ (CochainComplex.mappingCone.inl g).v (n + 1) n (by lia) ≫ inv n =
          (F.map ((CochainComplex.mappingCone.inl f).v p a (by lia))).app (G.X q) ≫
            ιMapBifunctor (CochainComplex.mappingCone f) G F _ a q n h' := by
      intro n p q h a ha h'
      obtain rfl : a = p - 1 := by lia
      simp [inv]
    have hι_inr_inv : ∀ (n p q : ℤ) (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) ⟨p, q⟩ = n),
        ιMapBifunctor Q G F _ p q n h ≫ (CochainComplex.mappingCone.inr g).f n ≫ inv n =
          (F.map ((CochainComplex.mappingCone.inr f).f p)).app (G.X q) ≫
            ιMapBifunctor (CochainComplex.mappingCone f) G F _ p q n h := by
      intro n p q h
      simp [inv]
    have hF : ∀ {X Y Z : C₁} (a : X ⟶ Y) (b : Y ⟶ Z) (W : C₂) {T : D}
        (t : (F.obj Z).obj W ⟶ T), (F.map a).app W ≫ (F.map b).app W ≫ t =
          (F.map (a ≫ b)).app W ≫ t := by
      intros
      simp
    refine ⟨Hom.isoOfComponents (fun n => Iso.mk (hom n) (inv n) ?_ ?_) ?_⟩
    · refine mapBifunctor.hom_ext (fun p q h => ?_)
      rw [comp_id, reassoc_of% (hι_hom n p q h (p + 1) (n + 1) rfl rfl (hπ_up_eq h (by ring))),
        Preadditive.add_comp, assoc, assoc, assoc, assoc,
        hι_inl_inv n (p + 1) q (hπ_up_eq h (by ring)) p rfl h, hι_inr_inv, hF, hF,
        ← Preadditive.add_comp, ← NatTrans.app_add, ← CategoryTheory.Functor.map_add,
        CochainComplex.mappingCone.id_X f p (p + 1) rfl, CategoryTheory.Functor.map_id, NatTrans.id_app, id_comp]
    · refine CochainComplex.mappingCone.ext_from g (n + 1) n rfl ?_ ?_
      · rw [comp_id]
        refine mapBifunctor.hom_ext (fun p q h => ?_)
        rw [reassoc_of% (hι_inl_inv n p q h (p - 1) (by ring) (hπ_up_eq h (by ring))),
          hι_hom n (p - 1) q (hπ_up_eq h (by ring)) p (n + 1) (by ring) rfl h]
        simp only [Preadditive.comp_add, hF, CochainComplex.mappingCone.inl_v_fst_v, CochainComplex.mappingCone.inl_v_snd_v,
          CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero, NatTrans.id_app, NatTrans.app_zero, id_comp,
          zero_comp, add_zero]
      · rw [comp_id]
        refine mapBifunctor.hom_ext (fun p q h => ?_)
        rw [reassoc_of% (hι_inr_inv n p q h),
          hι_hom n p q h (p + 1) (n + 1) rfl rfl (hπ_up_eq h (by ring))]
        simp only [Preadditive.comp_add, hF, CochainComplex.mappingCone.inr_f_fst_v, CochainComplex.mappingCone.inr_f_snd_v,
          CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero, NatTrans.id_app, NatTrans.app_zero, id_comp,
          zero_comp, zero_add]
    · rintro i _ rfl
      refine mapBifunctor.hom_ext (fun p q h => ?_)
      have h₁ : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          ⟨p + 1, q⟩ = i + 1 := hπ_up_eq h (by ring)
      have h₂ : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          ⟨p, q + 1⟩ = i + 1 := hπ_up_eq h (by ring)
      have h₃ : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          ⟨p + 1 + 1, q⟩ = i + 1 + 1 := hπ_up_eq h (by ring)
      have h₄ : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          ⟨p + 1, q + 1⟩ = i + 1 + 1 := hπ_up_eq h (by ring)
      dsimp only
      rw [reassoc_of% (hι_mapBifunctor_d_up (CochainComplex.mappingCone f) G p q i h (p + 1) (q + 1) (i + 1)
        rfl rfl h₁ h₂), reassoc_of% (hι_hom i p q h (p + 1) (i + 1) rfl rfl h₁)]
      refine CochainComplex.mappingCone.ext_to g (i + 1) (i + 1 + 1) rfl ?_ ?_
      · simp only [assoc, Preadditive.add_comp, Linear.units_smul_comp,
          CochainComplex.mappingCone.d_fst_v g i (i + 1) (i + 1 + 1) rfl rfl,
          hι_hom (i + 1) (p + 1) q h₁ (p + 1 + 1) (i + 1 + 1) rfl rfl h₃,
          hι_hom (i + 1) p (q + 1) h₂ (p + 1) (i + 1 + 1) rfl rfl h₄,
          Preadditive.comp_neg, CochainComplex.mappingCone.inl_v_fst_v, CochainComplex.mappingCone.inr_f_fst_v,
          CochainComplex.mappingCone.inl_v_fst_v_assoc, CochainComplex.mappingCone.inr_f_fst_v_assoc, comp_id, comp_zero,
          add_zero]
        rw [hι_mapBifunctor_d_up P G (p + 1) q (i + 1) h₁ (p + 1 + 1) (q + 1) (i + 1 + 1) rfl rfl
          h₃ h₄, hF, CochainComplex.mappingCone.d_fst_v f p (p + 1) (p + 1 + 1) rfl rfl]
        simp only [zero_comp, comp_zero, neg_zero, add_zero, CategoryTheory.Functor.map_neg,
          NatTrans.app_neg, CategoryTheory.Functor.map_comp, NatTrans.comp_app,
          Preadditive.neg_comp, Preadditive.comp_add, Preadditive.comp_neg, assoc,
          NatTrans.naturality_assoc, Int.negOnePow_succ, Units.neg_smul, Linear.comp_units_smul,
          neg_neg, neg_add_rev]
        exact add_comm _ _
      · simp only [assoc, Preadditive.add_comp, Preadditive.comp_add, Linear.units_smul_comp,
          CochainComplex.mappingCone.d_snd_v g i (i + 1) rfl,
          hι_hom (i + 1) (p + 1) q h₁ (p + 1 + 1) (i + 1 + 1) rfl rfl h₃,
          hι_hom (i + 1) p (q + 1) h₂ (p + 1) (i + 1 + 1) rfl rfl h₄,
          CochainComplex.mappingCone.inl_v_fst_v_assoc, CochainComplex.mappingCone.inl_v_snd_v_assoc,
          CochainComplex.mappingCone.inr_f_fst_v_assoc, CochainComplex.mappingCone.inr_f_snd_v_assoc, CochainComplex.mappingCone.inl_v_snd_v,
          CochainComplex.mappingCone.inr_f_snd_v, comp_id, zero_comp, comp_zero, add_zero, zero_add]
        simp only [hg, ι_mapBifunctorMap, HomologicalComplex.id_f,
          CategoryTheory.Functor.map_id, id_comp]
        rw [hι_mapBifunctor_d_up Q G p q i h (p + 1) (q + 1) (i + 1) rfl rfl h₁ h₂,
          hF ((CochainComplex.mappingCone f).d p (p + 1)), CochainComplex.mappingCone.d_snd_v f p (p + 1) rfl]
        simp only [CategoryTheory.Functor.map_add, NatTrans.app_add, Preadditive.add_comp,
          CategoryTheory.Functor.map_comp, NatTrans.comp_app, Preadditive.comp_add, assoc,
          NatTrans.naturality_assoc, Linear.comp_units_smul, add_assoc]
  have : HasTensor P G := fun _ => inferInstance
  have : HasTensor Q G := fun _ => inferInstance
  have : HasTensor (CochainComplex.mappingCone f) G := fun _ => inferInstance
  obtain ⟨e⟩ := h_iso (curriedTensor _) f G
  constructor
  · intro _ i
    exact (exactAt_iff_of_quasiIsoAt e.hom i).2
      (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.mappingCone_acyclic_of_quasiIso _ i)
  · intro hK
    exact TopCat.Sheaf.IsFlasque.BoundedBelowComplex.quasiIso_of_mappingCone_acyclic _
      (fun i => (exactAt_iff_of_quasiIsoAt e.hom i).1 (hK i))

end SheafOfModules
