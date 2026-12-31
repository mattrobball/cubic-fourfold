module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_identity_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.dm_cotangent_presentation_iso_naturality_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.left_unitor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_two_cell_whisker_comp_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_two_cell_whisker_second_comp_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_symm_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.etale_ringed_topos_composition_pentagon
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.right_unitor

/-!
# The comparison cell of a point that factors through a retraction

A square `t ≫ δ ≅ i ≫ s` and a retraction `a` of `δ` with `s ≫ a ≅ M` give a comparison `t ≅ i ≫ M`.
On étale topoi its comparison cell is the pasting of the comparison cells of the parts.
-/

public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A pasting of isomorphisms: two pentagons, two unit squares and one interchange square. -/
private theorem lift_cell_pasting {𝒞 : Type*} [Category 𝒞]
    {n₁ n₂ n₃ n₄ n₅ n₀ n P₁ P₁' P₁'' P₂ P₀ P R₂ R'' R' R₁ R₅ : 𝒞}
    {asc : n₂ ≅ n₁} {W : n₁ ≅ n₀} {ru : n₀ ≅ n} {ρ : n ≅ n₅} {Θ : n₂ ≅ n₃} {asc' : n₃ ≅ n₄}
    {Mm : n₄ ≅ n₅} {k₁ : n₁ ≅ P₁} {kk₁ : P₁ ≅ P₁'} {as₁ : P₁' ≅ P₁''} {k₂ : n₂ ≅ P₂}
    {kk₂ : P₂ ≅ P₁''} {k₃ : n₃ ≅ R₂} {kk₃ : R₂ ≅ R''} {k₄ : n₄ ≅ R₁} {kk₄ : R₁ ≅ R'}
    {as₂ : R' ≅ R''} {k₀ : n₀ ≅ P₀} {tw : P₀ ≅ P₁} {k₅ : n₅ ≅ R₅} {tm : R₅ ≅ R₁} {tθ : P₂ ≅ R₂}
    {Iw : P₀ ≅ P} {lam : P ≅ n}
    (pent₁ : asc ≪≫ k₁ ≪≫ kk₁ ≪≫ as₁ = k₂ ≪≫ kk₂)
    (pent₂ : asc' ≪≫ k₄ ≪≫ kk₄ ≪≫ as₂ = k₃ ≪≫ kk₃)
    (w₁ : k₀ ≪≫ tw = W.symm ≪≫ k₁) (w₂ : k₅ ≪≫ tm = Mm.symm ≪≫ k₄)
    (hn : Θ ≪≫ k₃ = k₂ ≪≫ tθ) (hru : ru = k₀ ≪≫ Iw ≪≫ lam)
    (H : asc ≪≫ W ≪≫ ru ≪≫ ρ = Θ ≪≫ asc' ≪≫ Mm) :
    ρ ≪≫ k₅ = lam.symm ≪≫ Iw.symm ≪≫ tw ≪≫ kk₁ ≪≫ as₁ ≪≫ (kk₂.symm ≪≫ tθ ≪≫ kk₃) ≪≫
      as₂.symm ≪≫ kk₄.symm ≪≫ tm.symm := by
  have hw₁ : tw = k₀.symm ≪≫ W.symm ≪≫ k₁ := by
    rw [← w₁, Iso.symm_self_id_assoc]
  have hw₂ : tm.symm = k₄.symm ≪≫ Mm ≪≫ k₅ := by
    have : tm = k₅.symm ≪≫ Mm.symm ≪≫ k₄ := by rw [← w₂, Iso.symm_self_id_assoc]
    rw [this]; ext; simp
  have hkk₂ : kk₂ = k₂.symm ≪≫ asc ≪≫ k₁ ≪≫ kk₁ ≪≫ as₁ := by
    rw [pent₁, Iso.symm_self_id_assoc]
  have hkk₃ : kk₃ = k₃.symm ≪≫ asc' ≪≫ k₄ ≪≫ kk₄ ≪≫ as₂ := by
    rw [pent₂, Iso.symm_self_id_assoc]
  have hn' : tθ = k₂.symm ≪≫ Θ ≪≫ k₃ := by
    rw [hn, Iso.symm_self_id_assoc]
  have hρ : ρ = ru.symm ≪≫ W.symm ≪≫ asc.symm ≪≫ Θ ≪≫ asc' ≪≫ Mm := by
    rw [← H]; ext; simp
  rw [hρ, hru, hw₁, hw₂, hkk₂, hkk₃, hn']
  ext
  simp

/-- The pasting of comparison cells, with the whiskerings collected. -/
private theorem collect_whiskerings {𝒜 ℬ 𝒞 𝒟 : Type*} [Category 𝒜] [Category ℬ] [Category 𝒞]
    [Category 𝒟] {t : 𝒜 ⥤ 𝒟} {A : 𝒜 ⥤ ℬ} {D : ℬ ⥤ 𝒜} {S : ℬ ⥤ 𝒞} {i : 𝒞 ⥤ 𝒟} {U U' : 𝒜 ⥤ 𝒜}
    {V : ℬ ⥤ 𝒟} {V' : ℬ ⥤ 𝒟} {M M' : 𝒜 ⥤ 𝒞} (K₁ : U ≅ A ⋙ D) (w : U ≅ U') (w' : U' ≅ U)
    (I : U' ≅ 𝟭 𝒜) (K₂ : V ≅ D ⋙ t) (θ : V ≅ V') (K₃ : V' ≅ S ⋙ i) (K₄ : M ≅ A ⋙ S)
    (m : M ≅ M') (m' : M' ≅ M) (hw : w' = w.symm) (hm : m' = m.symm) :
    (Functor.leftUnitor t).symm ≪≫ (Functor.isoWhiskerRight I t).symm ≪≫
        Functor.isoWhiskerRight w' t ≪≫ Functor.isoWhiskerRight K₁ t ≪≫ Functor.associator A D t ≪≫
          ((Functor.isoWhiskerLeft A K₂).symm ≪≫ Functor.isoWhiskerLeft A θ ≪≫
            Functor.isoWhiskerLeft A K₃) ≪≫
          (Functor.associator A S i).symm ≪≫ (Functor.isoWhiskerRight K₄ i).symm ≪≫
            (Functor.isoWhiskerRight m' i).symm =
      (Functor.leftUnitor t).symm ≪≫ Functor.isoWhiskerRight (K₁.symm ≪≫ w ≪≫ I).symm t ≪≫
        Functor.associator A D t ≪≫ Functor.isoWhiskerLeft A (K₂.symm ≪≫ θ ≪≫ K₃) ≪≫
          (Functor.associator A S i).symm ≪≫ Functor.isoWhiskerRight (K₄.symm ≪≫ m) i := by
  subst hw hm
  ext Q
  simp

/-- Whiskering the inverse of a 2-cell gives the inverse. -/
private theorem whiskerLeftIso_symm_cell {X Y Z : StackInGroupoids.{u}}
    (f : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    {g h : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor} (e : g ≅ h) :
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f e.symm =
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f e).symm :=
  Iso.ext rfl

/-- The associativity law of the composition comparisons, on inverse images. -/
private theorem etalePentagon_alpha {X Y Z U : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (hU : IsDeligneMumford U)
    (q : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (r : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (δ : U.toSchPseudofunctor ⟶ Z.toSchPseudofunctor) :
    (etaleRingedToposTwoCellIso hX hU
          (Pseudofunctor.StrongTrans.associator δ r q)).toGeometricIso.alpha ≪≫
        (etaleRingedToposCompositionIso (r.vcomp q) δ hX hZ hU).toGeometricIso.alpha ≪≫
          Functor.isoWhiskerRight
            (etaleRingedToposCompositionIso q r hX hY hZ).toGeometricIso.alpha
              (inducedEtaleRingedToposMorphism δ hZ hU).geometric.L ≪≫
            Functor.associator (inducedEtaleRingedToposMorphism q hX hY).geometric.L
              (inducedEtaleRingedToposMorphism r hY hZ).geometric.L
              (inducedEtaleRingedToposMorphism δ hZ hU).geometric.L =
        (etaleRingedToposCompositionIso q (δ.vcomp r) hX hY hU).toGeometricIso.alpha ≪≫
          Functor.isoWhiskerLeft (inducedEtaleRingedToposMorphism q hX hY).geometric.L
            (etaleRingedToposCompositionIso r δ hY hZ hU).toGeometricIso.alpha := by
  let Fq := inducedEtaleRingedToposMorphism q hX hY
  let Fr := inducedEtaleRingedToposMorphism r hY hZ
  let Fδ := inducedEtaleRingedToposMorphism δ hZ hU
  have ha : (RingedToposMorphism.associator Fq Fr Fδ).toGeometricIso.alpha =
      Functor.associator Fq.geometric.L Fr.geometric.L Fδ.geometric.L :=
    (RingedToposMorphism.geometricIsoFromInverseImage_projections
      (f := GeometricMorphism.comp (GeometricMorphism.comp Fq.geometric Fr.geometric) Fδ.geometric)
      (g := GeometricMorphism.comp Fq.geometric (GeometricMorphism.comp Fr.geometric Fδ.geometric))
      (Functor.associator Fq.geometric.L Fr.geometric.L Fδ.geometric.L)).1
  obtain ⟨e₁, e₂, he₁, he₂, hp⟩ := etaleRingedToposComposition_pentagon hX hY hZ hU q r δ
  have h1 := congrArg (fun t => t.toGeometricIso.alpha) hp
  simp only [RingedToposMorphism.Iso.trans_alpha, he₁, he₂] at h1
  rw [ha] at h1
  exact h1

/-- The right unit law of the composition comparisons, on inverse images. -/
private theorem etaleRightUnit_alpha {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor) :
    (etaleRingedToposTwoCellIso hX hY
        (Pseudofunctor.StrongTrans.rightUnitor f)).toGeometricIso.alpha =
      (etaleRingedToposCompositionIso (𝟙 X.toSchPseudofunctor) f hX hX hY).toGeometricIso.alpha ≪≫
        Functor.isoWhiskerRight (etaleRingedToposIdentityIso X hX).toGeometricIso.alpha
          (inducedEtaleRingedToposMorphism f hX hY).geometric.L ≪≫
        Functor.leftUnitor (inducedEtaleRingedToposMorphism f hX hY).geometric.L := by
  let F := inducedEtaleRingedToposMorphism f hX hY
  have hl : (RingedToposMorphism.leftUnitor F).toGeometricIso.alpha =
      Functor.leftUnitor F.geometric.L :=
    (RingedToposMorphism.geometricIsoFromInverseImage_projections
      (f := GeometricMorphism.comp (GeometricMorphism.id _) F.geometric) (g := F.geometric)
      (Functor.leftUnitor F.geometric.L)).1
  obtain ⟨c, hc, hru⟩ := etaleRingedTopos_rightUnit hX hY f
  have h1 := congrArg (fun t => t.toGeometricIso.alpha) hru
  simp only [RingedToposMorphism.Iso.trans_alpha, hc] at h1
  rw [hl] at h1
  exact h1

set_option backward.isDefEq.respectTransparency false in
/-- The comparison cell of a point that factors through a retraction is the pasting of the
comparison cells of the retraction, of the square and of the factorization. -/
@[blueprint "etale_cell_of_retraction_of_square"]
theorem etaleCell_of_retraction_of_square
    {W D T T' : StackInGroupoids.{u}} (hW : IsDeligneMumford W) (hD : IsDeligneMumford D)
    (hT : IsDeligneMumford T) (hT' : IsDeligneMumford T')
    (δ : W.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (a : D.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
    (w : δ ≫ a ≅ 𝟙 W.toSchPseudofunctor)
    (t : T.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
    (i : T.toSchPseudofunctor ⟶ T'.toSchPseudofunctor)
    (s : T'.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (θ : t ≫ δ ≅ i ≫ s)
    (M : T'.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
    (m : s ≫ a ≅ M) (ρ : t ≅ i ≫ M)
    (H : Pseudofunctor.StrongTrans.associator t δ a ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t w ≪≫
          Pseudofunctor.StrongTrans.rightUnitor t ≪≫ ρ =
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ a ≪≫
        Pseudofunctor.StrongTrans.associator i s a ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i m) :
    (etaleRingedToposTwoCellIso hW hT ρ).toGeometricIso.alpha ≪≫
        (etaleRingedToposCompositionIso M i hW hT' hT).toGeometricIso.alpha =
      (Functor.leftUnitor (inducedEtaleRingedToposMorphism t hW hT).geometric.L).symm ≪≫
        Functor.isoWhiskerRight ((ringedToposIsoSymm (etaleRingedToposCompositionIso a δ hW hD hW)).trans
            ((etaleRingedToposTwoCellIso hW hW w).trans
              (etaleRingedToposIdentityIso W hW))).toGeometricIso.alpha.symm
          (inducedEtaleRingedToposMorphism t hW hT).geometric.L ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (inducedEtaleRingedToposMorphism a hW hD).geometric.L
          ((ringedToposIsoSymm (etaleRingedToposCompositionIso δ t hD hW hT)).trans
            ((etaleRingedToposTwoCellIso hD hT θ).trans
              (etaleRingedToposCompositionIso s i hD hT' hT))).toGeometricIso.alpha ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight
          ((ringedToposIsoSymm (etaleRingedToposCompositionIso a s hW hD hT')).trans
            (etaleRingedToposTwoCellIso hW hT' m)).toGeometricIso.alpha
          (inducedEtaleRingedToposMorphism i hT' hT).geometric.L := by
  have p₁ := etalePentagon_alpha hW hD hW hT a δ t
  have p₂ := etalePentagon_alpha hW hD hT' hT a s i
  have w₁ := etaleTwoCellWhiskerComp_alpha hW hW hD hT a δ t w.symm
  have w₂ := etaleTwoCellWhiskerComp_alpha hW hT' hD hT a s i m.symm
  have hn := etaleTwoCellWhiskerSecondComp_alpha hW hD hT a θ
  have hru' := etaleRightUnit_alpha hW hT t
  have hH := congrArg (fun z => (etaleRingedToposTwoCellIso hW hT z).toGeometricIso.alpha) H
  simp only [etaleRingedToposTwoCellIso_trans, RingedToposMorphism.Iso.trans_alpha] at hH
  have hs₁ : (etaleRingedToposTwoCellIso hW hT
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t w.symm)).toGeometricIso.alpha =
      (etaleRingedToposTwoCellIso hW hT
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t w)).toGeometricIso.alpha.symm :=
    (congrArg (fun z => (etaleRingedToposTwoCellIso hW hT z).toGeometricIso.alpha)
      (whiskerLeftIso_symm_cell t w)).trans (etaleRingedToposTwoCellIso_symm_alpha hW hT
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t w))
  have hs₂ : (etaleRingedToposTwoCellIso hW hT
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i m.symm)).toGeometricIso.alpha =
      (etaleRingedToposTwoCellIso hW hT
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i m)).toGeometricIso.alpha.symm :=
    (congrArg (fun z => (etaleRingedToposTwoCellIso hW hT z).toGeometricIso.alpha)
      (whiskerLeftIso_symm_cell i m)).trans (etaleRingedToposTwoCellIso_symm_alpha hW hT
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i m))
  have w₁' := w₁.trans (congrArg (· ≪≫ _) hs₁)
  have w₂' := w₂.trans (congrArg (· ≪≫ _) hs₂)
  have hsw := etaleRingedToposTwoCellIso_symm_alpha hW hW w
  have hsm := etaleRingedToposTwoCellIso_symm_alpha hW hT' m
  have key := lift_cell_pasting p₁ p₂ w₁' w₂' hn hru' hH
  rw [RingedToposMorphism.Iso.trans_alpha, RingedToposMorphism.Iso.trans_alpha,
    RingedToposMorphism.Iso.trans_alpha, RingedToposMorphism.Iso.trans_alpha,
    RingedToposMorphism.Iso.trans_alpha, ringedToposIsoSymm_alpha, ringedToposIsoSymm_alpha,
    ringedToposIsoSymm_alpha]
  exact key.trans (collect_whiskerings _ _ _ _ _ _ _ _ _ _ hsw hsm)

/-- The left unit law of the composition comparisons, on inverse images. -/
private theorem etaleLeftUnit_alpha {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) (f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor) :
    (etaleRingedToposTwoCellIso hX hY
        (Pseudofunctor.StrongTrans.leftUnitor f)).toGeometricIso.alpha =
      (etaleRingedToposCompositionIso f (𝟙 Y.toSchPseudofunctor) hX hY hY).toGeometricIso.alpha ≪≫
        Functor.isoWhiskerLeft (inducedEtaleRingedToposMorphism f hX hY).geometric.L
          (etaleRingedToposIdentityIso Y hY).toGeometricIso.alpha ≪≫
        Functor.rightUnitor (inducedEtaleRingedToposMorphism f hX hY).geometric.L := by
  let F := inducedEtaleRingedToposMorphism f hX hY
  have hl : (RingedToposMorphism.rightUnitor F).toGeometricIso.alpha =
      Functor.rightUnitor F.geometric.L :=
    (RingedToposMorphism.geometricIsoFromInverseImage_projections
      (f := GeometricMorphism.comp F.geometric (GeometricMorphism.id _)) (g := F.geometric)
      (Functor.rightUnitor F.geometric.L)).1
  obtain ⟨c, hc, hru⟩ := etaleRingedTopos_leftUnit hX hY f
  have h1 := congrArg (fun t => t.toGeometricIso.alpha) hru
  simp only [RingedToposMorphism.Iso.trans_alpha, hc] at h1
  rw [hl] at h1
  exact h1

/-- A pasting of isomorphisms: a pentagon, an interchange square and a unit square. -/
private theorem retraction_comp_pasting {𝒞 : Type*} [Category 𝒞]
    {n n₀ n₁ n₂ P₀ P₀' P₁ P₂ R₁ R₂ : 𝒞}
    {L : n₀ ≅ n} {A : n₀ ≅ n₁} {asc : n₁ ≅ n₂} {kM : n₂ ≅ R₁} {kk : R₁ ≅ R₂} {as : R₂ ≅ P₂}
    {k₂ : n₁ ≅ P₁} {kk₂ : P₁ ≅ P₂} {k₀ : n₀ ≅ P₀} {tw : P₀ ≅ P₁} {Iw : P₀ ≅ P₀'} {ru : P₀' ≅ n}
    (pent : asc ≪≫ kM ≪≫ kk ≪≫ as = k₂ ≪≫ kk₂) (wh : A ≪≫ k₂ = k₀ ≪≫ tw)
    (lu : L = k₀ ≪≫ Iw ≪≫ ru) :
    (L.symm ≪≫ A ≪≫ asc) ≪≫ kM =
      ru.symm ≪≫ Iw.symm ≪≫ tw ≪≫ kk₂ ≪≫ as.symm ≪≫ kk.symm := by
  have h₁ : kk₂ = k₂.symm ≪≫ asc ≪≫ kM ≪≫ kk ≪≫ as := by rw [pent, Iso.symm_self_id_assoc]
  have h₂ : tw = k₀.symm ≪≫ A ≪≫ k₂ := by rw [wh, Iso.symm_self_id_assoc]
  rw [h₁, h₂, lu]
  ext
  simp

/-- The pasting for a composite, with the whiskerings collected. -/
private theorem collect_whiskerings_left {𝒱 𝒜 ℬ : Type*} [Category 𝒱] [Category 𝒜] [Category ℬ]
    {m : 𝒱 ⥤ 𝒜} {A : 𝒜 ⥤ ℬ} {D : ℬ ⥤ 𝒜} {M : 𝒱 ⥤ ℬ} {U U' : 𝒜 ⥤ 𝒜} (K₁ : U ≅ A ⋙ D)
    (w : U ≅ U') (w' : U' ≅ U) (I : U' ≅ 𝟭 𝒜) (K₂ : M ≅ m ⋙ A) (hw : w' = w.symm) :
    (Functor.rightUnitor m).symm ≪≫ (Functor.isoWhiskerLeft m I).symm ≪≫
        Functor.isoWhiskerLeft m w' ≪≫ Functor.isoWhiskerLeft m K₁ ≪≫
          (Functor.associator m A D).symm ≪≫ (Functor.isoWhiskerRight K₂ D).symm =
      (Functor.rightUnitor m).symm ≪≫ Functor.isoWhiskerLeft m (K₁.symm ≪≫ w ≪≫ I).symm ≪≫
        (Functor.associator m A D).symm ≪≫ Functor.isoWhiskerRight K₂.symm D := by
  subst hw
  ext Q
  simp

set_option backward.isDefEq.respectTransparency false in
/-- For a retraction `a` of `δ` and a morphism `m` from the source of `δ`, the comparison cell of the
factorization of `m` through `δ` is the pasting of the comparison cells of the retraction and of the
composite of `a` and `m`. -/
theorem etaleCell_of_retraction_comp
    {V W D : StackInGroupoids.{u}} (hV : IsDeligneMumford V) (hW : IsDeligneMumford W)
    (hD : IsDeligneMumford D)
    (δ : W.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (a : D.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
    (w : δ ≫ a ≅ 𝟙 W.toSchPseudofunctor)
    (m : W.toSchPseudofunctor ⟶ V.toSchPseudofunctor) :
    (etaleRingedToposTwoCellIso hV hW ((Pseudofunctor.StrongTrans.leftUnitor m).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) w.symm m ≪≫
            Pseudofunctor.StrongTrans.associator δ a m)).toGeometricIso.alpha ≪≫
        (etaleRingedToposCompositionIso (a ≫ m) δ hV hD hW).toGeometricIso.alpha =
      (Functor.rightUnitor (inducedEtaleRingedToposMorphism m hV hW).geometric.L).symm ≪≫
        Functor.isoWhiskerLeft (inducedEtaleRingedToposMorphism m hV hW).geometric.L
          ((ringedToposIsoSymm (etaleRingedToposCompositionIso a δ hW hD hW)).trans
            ((etaleRingedToposTwoCellIso hW hW w).trans
              (etaleRingedToposIdentityIso W hW))).toGeometricIso.alpha.symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight
          (ringedToposIsoSymm (etaleRingedToposCompositionIso m a hV hW hD)).toGeometricIso.alpha
          (inducedEtaleRingedToposMorphism δ hD hW).geometric.L := by
  have pent := etalePentagon_alpha hV hW hD hW m a δ
  have wh := etaleTwoCellWhiskerSecondComp_alpha hV hW hW m w.symm
  have lu := etaleLeftUnit_alpha hV hW m
  have hs := etaleRingedToposTwoCellIso_symm_alpha hV hW (Pseudofunctor.StrongTrans.leftUnitor m)
  have hsw := etaleRingedToposTwoCellIso_symm_alpha hW hW w
  have key := retraction_comp_pasting pent wh lu
  rw [etaleRingedToposTwoCellIso_trans, etaleRingedToposTwoCellIso_trans,
    RingedToposMorphism.Iso.trans_alpha, RingedToposMorphism.Iso.trans_alpha, hs,
    RingedToposMorphism.Iso.trans_alpha, RingedToposMorphism.Iso.trans_alpha,
    ringedToposIsoSymm_alpha, ringedToposIsoSymm_alpha]
  exact key.trans (collect_whiskerings_left _ _ _ _ _ hsw)

end HodgeAtoms.Stack
