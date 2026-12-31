module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso
import Mathlib.CategoryTheory.Adjunction.Mates

public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- For a 2-commutative square of ringed topoi `rZ ∘ εQ ≅ εP ∘ η`, if `φ_et : η^* E_P ⟶ E_Q`
is an isomorphism, the vertical counits at `E_P` and `E_Q` are isomorphisms, and the target-side
vertical units at `rZ^* (εP_* E_P)` and `εQ_* E_Q` are isomorphisms, then there is a morphism
`ψ_Z : εP_* E_P ⟶ rZ_* (εQ_* E_Q)` whose pullback adjoint along `rZ` is an isomorphism and whose
action on sections agrees with the underlying geometric 2-isomorphism transport. -/
@[blueprint "smooth_chart_absolute_derivation_m_iso.etale_zariski_mate_is_iso"]
theorem ringedToposSquareTransport_exists_isIso
    {C₁ C₂ C₃ C₄ : Type (u + 1)}
    [Category.{u + 1} C₁] [Category.{u + 1} C₂] [Category.{u + 1} C₃] [Category.{u + 1} C₄]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {J₃ : GrothendieckTopology C₃} {J₄ : GrothendieckTopology C₄}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J₁ AddCommGrpCat.{u + 1}]
    [J₁.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J₂ AddCommGrpCat.{u + 1}]
    [J₂.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J₃ AddCommGrpCat.{u + 1}]
    [J₃.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [J₄.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J₄ AddCommGrpCat.{u + 1}]
    [J₄.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
    {R₃ : Sheaf J₃ CommRingCat.{u + 1}} {R₄ : Sheaf J₄ CommRingCat.{u + 1}}
    (rZ : Sheaf.RingedToposMorphism R₁ R₂)
    (εP : Sheaf.RingedToposMorphism R₁ R₃)
    (εQ : Sheaf.RingedToposMorphism R₂ R₄)
    (η : Sheaf.RingedToposMorphism R₃ R₄)
    (t : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rZ εQ)
      (Sheaf.RingedToposMorphism.comp εP η))
    {E_P : SheafOfModules.{u + 1} (ringCatSheaf R₃)}
    {E_Q : SheafOfModules.{u + 1} (ringCatSheaf R₄)}
    (φ_et : (Sheaf.modulePullback R₃ R₄ η).obj E_P ⟶ E_Q) [IsIso φ_et]
    [IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _ εP).counit.app E_P)]
    [IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _ εQ).counit.app E_Q)]
    [IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _ εQ).unit.app
      ((Sheaf.modulePullback _ _ rZ).obj ((Sheaf.moduleDirectImage εP).obj E_P)))]
    [IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _ εQ).unit.app
      ((Sheaf.moduleDirectImage εQ).obj E_Q))] :
    ∃ ψ_Z : (Sheaf.moduleDirectImage εP).obj E_P ⟶
        (Sheaf.moduleDirectImage rZ).obj ((Sheaf.moduleDirectImage εQ).obj E_Q),
      IsIso (((Sheaf.modulePullbackDirectImageAdjunction _ _ rZ).homEquiv _ _).symm ψ_Z) ∧
      ∀ (U' : C₁ᵒᵖ) (x₀ : ((Sheaf.moduleDirectImage εP).obj E_P).val.obj U'),
        ψ_Z.val.app U' x₀ =
          (t.toGeometricIso.beta.inv.app ((SheafOfModules.toSheaf (ringCatSheaf R₄) ⋙
            sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj E_Q)).hom.app U'
            ((εP.geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf R₃) ⋙
              sheafCompose _ (forget AddCommGrpCat.{u + 1})).map
                ((Sheaf.modulePullbackDirectImageAdjunction _ _ η).homEquiv E_P E_Q φ_et))).hom.app
              U' x₀) := by
  let adj_εP := Sheaf.modulePullbackDirectImageAdjunction _ _ εP
  let adj_εQ := Sheaf.modulePullbackDirectImageAdjunction _ _ εQ
  let adj_η := Sheaf.modulePullbackDirectImageAdjunction _ _ η
  let adj_rZ := Sheaf.modulePullbackDirectImageAdjunction _ _ rZ
  let m_et := adj_η.homEquiv E_P E_Q φ_et
  let R_iso : Sheaf.moduleDirectImage η ⋙ Sheaf.moduleDirectImage εP ≅
      Sheaf.moduleDirectImage εQ ⋙ Sheaf.moduleDirectImage rZ :=
    Sheaf.moduleDirectImageCompIso εP η ≪≫
      Sheaf.moduleDirectImageTwoIso t ≪≫
      (Sheaf.moduleDirectImageCompIso rZ εQ).symm
  let ψ_Z : (Sheaf.moduleDirectImage εP).obj E_P ⟶
      (Sheaf.moduleDirectImage rZ).obj ((Sheaf.moduleDirectImage εQ).obj E_Q) :=
    (Sheaf.moduleDirectImage εP).map m_et ≫
      (Sheaf.moduleDirectImageCompIso εP η).hom.app E_Q ≫
      (Sheaf.moduleDirectImageTwoIso t).hom.app E_Q ≫
      (Sheaf.moduleDirectImageCompIso rZ εQ).inv.app E_Q
  refine ⟨ψ_Z, ?_, fun _ _ => rfl⟩
  have hψ : ψ_Z = (Sheaf.moduleDirectImage εP).map m_et ≫ R_iso.hom.app E_Q := by
    simp only [ψ_Z, R_iso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  rw [hψ]
  have isIso_mate :
      ∀ {D₁ D₂ D₃ D₄ : Type (u + 2)}
        [Category.{u + 1} D₁] [Category.{u + 1} D₂] [Category.{u + 1} D₃] [Category.{u + 1} D₄]
        {LεP : D₁ ⥤ D₃} {RεP : D₃ ⥤ D₁} (aεP : LεP ⊣ RεP)
        {LεQ : D₂ ⥤ D₄} {RεQ : D₄ ⥤ D₂} (aεQ : LεQ ⊣ RεQ)
        {Lη : D₃ ⥤ D₄} {Rη : D₄ ⥤ D₃} (aη : Lη ⊣ Rη)
        {LrZ : D₁ ⥤ D₂} {RrZ : D₂ ⥤ D₁} (arZ : LrZ ⊣ RrZ)
        (Riso : Rη ⋙ RεP ≅ RεQ ⋙ RrZ)
        {EP : D₃} {EQ : D₄} (φ : Lη.obj EP ⟶ EQ) [IsIso φ]
        [IsIso (aεP.counit.app EP)]
        [IsIso (aεQ.counit.app EQ)]
        [IsIso (aεQ.unit.app (LrZ.obj (RεP.obj EP)))]
        [IsIso (aεQ.unit.app (RεQ.obj EQ))],
        IsIso ((arZ.homEquiv (RεP.obj EP) (RεQ.obj EQ)).symm
          (RεP.map (aη.homEquiv EP EQ φ) ≫ Riso.hom.app EQ)) := by
    intro D₁ D₂ D₃ D₄ _ _ _ _ LεP RεP aεP LεQ RεQ aεQ Lη Rη aη LrZ RrZ arZ
      Riso EP EQ φ _ _ _ _ _
    let adj₁ := aεP.comp aη
    let adj₂ := arZ.comp aεQ
    let L_iso := (CategoryTheory.conjugateIsoEquiv adj₁ adj₂).symm Riso
    let ψ : RεP.obj EP ⟶ RrZ.obj (RεQ.obj EQ) :=
      RεP.map (aη.homEquiv EP EQ φ) ≫ Riso.hom.app EQ
    let e_Z : LrZ.obj (RεP.obj EP) ⟶ RεQ.obj EQ :=
      (arZ.homEquiv (RεP.obj EP) (RεQ.obj EQ)).symm ψ
    have h1 : adj₁.homEquiv (RεP.obj EP) EQ (Lη.map (aεP.counit.app EP) ≫ φ) =
        RεP.map (aη.homEquiv EP EQ φ) := by
      simp only [adj₁, Adjunction.comp_homEquiv, Equiv.trans_apply]
      rw [aη.homEquiv_naturality_left, aεP.homEquiv_unit, Functor.map_comp,
        ← Category.assoc, aεP.right_triangle_components, Category.id_comp]
      rfl
    have h2 : adj₂.homEquiv (RεP.obj EP) EQ
        (L_iso.hom.app (RεP.obj EP) ≫ Lη.map (aεP.counit.app EP) ≫ φ) = ψ := by
      rw [adj₂.homEquiv_unit, Functor.map_comp, ← Category.assoc]
      have hconj := unit_conjugateEquiv_symm adj₁ adj₂ Riso.hom (RεP.obj EP)
      dsimp only [L_iso]
      rw [CategoryTheory.conjugateIsoEquiv_symm_apply_hom, ← hconj, Category.assoc,
        ← Riso.hom.naturality, ← Category.assoc, ← adj₁.homEquiv_unit, h1]
    have h3 : adj₂.homEquiv (RεP.obj EP) EQ ((aεQ.homEquiv _ EQ).symm e_Z) = ψ := by
      simp only [adj₂, Adjunction.comp_homEquiv, Equiv.trans_apply]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hadj : (aεQ.homEquiv _ EQ).symm e_Z =
        L_iso.hom.app (RεP.obj EP) ≫ Lη.map (aεP.counit.app EP) ≫ φ :=
      (adj₂.homEquiv _ _).injective (h3.trans h2.symm)
    have hSymmIso : IsIso ((aεQ.homEquiv _ EQ).symm e_Z) := by
      rw [hadj]
      infer_instance
    rw [aεQ.homEquiv_symm_apply] at hSymmIso
    have : IsIso (LεQ.map e_Z) := IsIso.of_isIso_comp_right (LεQ.map e_Z) (aεQ.counit.app EQ)
    have hnat := aεQ.unit.naturality e_Z
    dsimp only [Functor.id_map, Functor.comp_map] at hnat
    have : IsIso (e_Z ≫ aεQ.unit.app (RεQ.obj EQ)) := by
      rw [hnat]
      infer_instance
    exact IsIso.of_isIso_comp_right e_Z (aεQ.unit.app (RεQ.obj EQ))
  exact isIso_mate adj_εP adj_εQ adj_η adj_rZ R_iso φ_et

end HodgeAtoms.Stack
