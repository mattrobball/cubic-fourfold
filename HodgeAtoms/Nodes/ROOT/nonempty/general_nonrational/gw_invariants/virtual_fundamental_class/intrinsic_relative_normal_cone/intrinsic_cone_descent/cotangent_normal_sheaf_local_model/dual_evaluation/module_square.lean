module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_coherence
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullbackComp_exists.monoidal.canonical

/-! # Comparisons of pullbacks of duals around a square

For a commuting square of ringed topoi, the two ways of comparing the pullback of the dual of a
sheaf of modules with the dual of its pullback agree. -/

public section

open CategoryTheory MonoidalCategory MonoidalClosed
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

/-- Let `F ⋙ F'` and `G ⋙ G'` be composites of monoidal functors of closed monoidal categories, both
identified with a monoidal functor `H` by monoidal isomorphisms. Then the comparison of the image of
a dual with the dual of the image along `F ⋙ F'` agrees with the one along `G ⋙ G'`. -/
theorem monoidalInternalDualComparison_square {C D D' E : Type*} [Category* C] [Category* D]
    [Category* D'] [Category* E] [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory D']
    [MonoidalCategory E] [MonoidalClosed C] [MonoidalClosed D] [MonoidalClosed D']
    [MonoidalClosed E] (F : C ⥤ D) (F' : D ⥤ E) (G : C ⥤ D') (G' : D' ⥤ E) (H : C ⥤ E)
    [F.Monoidal] [F'.Monoidal] [G.Monoidal] [G'.Monoidal] [H.Monoidal]
    (a : F ⋙ F' ≅ H) (b : G ⋙ G' ≅ H) (ha : NatTrans.IsMonoidal a.hom)
    (hb : NatTrans.IsMonoidal b.hom) (X : C) :
    F'.map (monoidalInternalDualComparison F X) ≫ monoidalInternalDualComparison F' (F.obj X) =
      (a.hom.app ((ihom X).obj (𝟙_ C)) ≫ b.inv.app ((ihom X).obj (𝟙_ C))) ≫
        (G'.map (monoidalInternalDualComparison G X) ≫
          monoidalInternalDualComparison G' (G.obj X)) ≫
        (pre (a.hom.app X ≫ b.inv.app X)).app (𝟙_ E) := by
  have hbs : NatTrans.IsMonoidal b.symm.hom := Iso.instIsMonoidalInvFunctor b
  have h₁ := (monoidalInternalDualCoherence (F := F ⋙ F') (G := H) (H := 𝟭 E) X X (𝟙 X) a).2.2.2
  have h₂ := (monoidalInternalDualCoherence (F := H) (G := G ⋙ G') (H := 𝟭 E) X X (𝟙 X)
    b.symm).2.2.2
  have hF : NatTrans.IsMonoidal (Iso.refl F).hom := inferInstanceAs (NatTrans.IsMonoidal (𝟙 F))
  have hG : NatTrans.IsMonoidal (Iso.refl G).hom := inferInstanceAs (NatTrans.IsMonoidal (𝟙 G))
  have h₃ := (monoidalInternalDualCoherence (F := F) (G := F) (H := F') X X (𝟙 X)
    (Iso.refl F)).2.2.1
  have h₄ := (monoidalInternalDualCoherence (F := G) (G := G) (H := G') X X (𝟙 X)
    (Iso.refl G)).2.2.1
  have hpre : (pre (a.hom.app X ≫ b.inv.app X)).app (𝟙_ E) =
      (pre (b.inv.app X)).app (𝟙_ E) ≫ (pre (a.hom.app X)).app (𝟙_ E) := by
    rw [MonoidalClosed.pre_map, NatTrans.comp_app]
  rw [← h₃, ← h₄, ← h₁, ← h₂, hpre]
  simp only [Category.assoc, Iso.symm_hom]

/-- The left adjoint of a composite of isomorphisms of right adjoints. -/
private theorem conjugateIso_symm_trans {A B : Type*} [Category* A] [Category* B]
    {L₁ L₂ L₃ : A ⥤ B} {R₁ R₂ R₃ : B ⥤ A} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃)
    (α : R₂ ≅ R₁) (β : R₃ ≅ R₂) :
    (conjugateIsoEquiv adj₁ adj₃).symm (α.symm ≪≫ β.symm) =
      ((conjugateIsoEquiv adj₂ adj₁).symm α ≪≫
        ((conjugateIsoEquiv adj₂ adj₃).symm β.symm).symm).symm := by
  apply Iso.ext
  exact (conjugateEquiv_symm_comp adj₁ adj₂ adj₃ α.inv β.inv).symm

universe w

variable {C D C' D' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K' AddCommGrpCat.{w}] [K'.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The identification of the pullback along `h` and then `f'` with the pullback along a morphism
isomorphic to the composite is compatible with tensor products and units. -/
private theorem modulePullback_twoIso_compIso_isMonoidal (h : RingedToposMorphism R R')
    (f' : RingedToposMorphism R' S') (k : RingedToposMorphism R S')
    (e : RingedToposMorphism.Iso k (h.comp f')) :
    letI := modulePullbackMonoidal R R' h
    letI := modulePullbackMonoidal R' S' f'
    letI := modulePullbackMonoidal R S' k
    NatTrans.IsMonoidal
      (modulePullbackTwoIso.{w} (R := R) (S := S') (f := k) (f' := h.comp f') e ≪≫
        modulePullbackCompIso h f').symm.hom := by
  have hm := dmModulePullbackComp_exists_monoidal_canonical_aux_term h f' k e
  rw [modulePullbackTwoIso_def, modulePullbackCompIso_def]
  rw [conjugateIso_symm_trans _ (modulePullbackDirectImageAdjunction R S' (h.comp f'))] at hm
  exact hm

/-- For a commuting square of ringed topoi, comparing the pullback of the dual of a sheaf of modules
with the dual of its pullback along one side of the square agrees with comparing them along the
other side. -/
theorem modulePullback_dualComparison_square
    (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
    (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
    (e : RingedToposMorphism.Iso (f.comp g) (h.comp f')) :
    letI := modulePullbackMonoidal R S f
    letI := modulePullbackMonoidal R' S' f'
    letI := modulePullbackMonoidal R R' h
    letI := modulePullbackMonoidal S S' g
    let σ := (modulePullbackCompIso h f').symm ≪≫
      (modulePullbackTwoIso.{w} (R := R) (S := S') (f := f.comp g) (f' := h.comp f') e).symm ≪≫
        modulePullbackCompIso f g
    ∀ X : SheafOfModules.{w} (ringCatSheaf R),
      (modulePullback R' S' f').map (monoidalInternalDualComparison (modulePullback R R' h) X) ≫
          monoidalInternalDualComparison (modulePullback R' S' f') ((modulePullback R R' h).obj X) =
        σ.hom.app ((ihom X).obj (𝟙_ _)) ≫
          ((modulePullback S S' g).map (monoidalInternalDualComparison (modulePullback R S f) X) ≫
            monoidalInternalDualComparison (modulePullback S S' g)
              ((modulePullback R S f).obj X)) ≫
          (pre (σ.hom.app X)).app (𝟙_ _) := by
  intro σ X
  let _ := modulePullbackMonoidal R S f
  let _ := modulePullbackMonoidal R' S' f'
  let _ := modulePullbackMonoidal R R' h
  let _ := modulePullbackMonoidal S S' g
  let _ := modulePullbackMonoidal R S' (f.comp g)
  have ha := modulePullback_twoIso_compIso_isMonoidal h f' (f.comp g) e
  have hb := modulePullback_twoIso_compIso_isMonoidal f g (f.comp g)
    (RingedToposMorphism.Iso.refl (f.comp g))
  have hs := monoidalInternalDualComparison_square (modulePullback R R' h)
    (modulePullback R' S' f') (modulePullback R S f) (modulePullback S S' g)
    (modulePullback R S' (f.comp g)) _ _ ha hb X
  have hσ : ∀ Y, (modulePullbackTwoIso.{w} (R := R) (S := S') (f := f.comp g) (f' := h.comp f') e ≪≫
        modulePullbackCompIso h f').symm.hom.app Y ≫
      (modulePullbackTwoIso.{w} (R := R) (S := S') (f := f.comp g) (f' := f.comp g)
        (RingedToposMorphism.Iso.refl (f.comp g)) ≪≫
        modulePullbackCompIso f g).symm.inv.app Y = σ.hom.app Y := by
    intro Y
    rw [modulePullbackTwoIso_refl_apply]
    simp only [σ, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv, Iso.trans_hom, Iso.refl_hom,
      NatTrans.comp_app, NatTrans.id_app, Category.id_comp, Category.assoc]
  rw [hσ, hσ] at hs
  exact hs

end HodgeAtoms
