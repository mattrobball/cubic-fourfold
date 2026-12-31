module

public meta import HodgeAtoms.Blueprint.Attr
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Separated
import TauCeti.AlgebraicGeometry.IdealSheaf.Power
import TauCeti.AlgebraicGeometry.IdealSheaf.QuotientSequence
import StacksFrontier.AlgebraicGeometry.Modules.PullbackVanishing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_map_difference_homotopy_public.chooseAmbientDifferenceModels
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.geometric_relative_ambient_difference
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.UniversallyInjective.SquaringMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.affine_diagonal_conormal_difference_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.geometric_relative_ambient_difference.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_chart_fppf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_atlas_lift.square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_flat_conormal_iso
import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le
import StacksFrontier.AlgebraicGeometry.Descent.SectionsPullbackComparison.ArbitraryModule.LocalSurjectivity
import StacksFrontier.AlgebraicGeometry.Descent.SectionsPullbackComparison.PullbackSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.conormal_square_section_formula

public noncomputable section

open CategoryTheory Bicategory Pseudofunctor AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "SS" X:arg => StackInGroupoids.toSchPseudofunctor (schemeStack X)
local notation "PB" f:arg => Scheme.Modules.pullback f

universe u


set_option backward.isDefEq.respectTransparency false in
/-- Section formula for the Cartesian conormal comparison. -/
theorem conormalCartesianMap_app_pullbackSectionsLE_cart
    {U' P' W' Z : Scheme.{u}} {ii' : U' ⟶ P'}
    [IsClosedImmersion ii']
    {g : Z ⟶ U'} {r : W' ⟶ P'} {j : Z ⟶ W'} [IsClosedImmersion j]
    (cart : IsPullback j g r ii') (V' : P'.Opens) (x' : Γ(ii'.ker.sheaf, V')) :
    ∃ x'' : Γ(j.ker.sheaf, r ⁻¹ᵁ V'),
      Scheme.Modules.Hom.app j.ker.sheafι (r ⁻¹ᵁ V') x'' =
        r.appLE V' (r ⁻¹ᵁ V') le_rfl (Scheme.Modules.Hom.app ii'.ker.sheafι V' x') ∧
      ∀ (O : Z.Opens) (hO : O ≤ g ⁻¹ᵁ (ii' ⁻¹ᵁ V')) (hO' : O ≤ j ⁻¹ᵁ (r ⁻¹ᵁ V')),
        (conormalCartesianMap cart).app O
          (g.pullbackSectionsLE ii'.conormal.obj (ii' ⁻¹ᵁ V') O hO
            (Scheme.Modules.Hom.app ii'.conormalObjIsoPullbackKer.inv _
              (ii'.pullbackSectionsLE ii'.ker.sheaf V' (ii' ⁻¹ᵁ V') le_rfl x'))) =
          Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv O
            (j.pullbackSectionsLE j.ker.sheaf (r ⁻¹ᵁ V') O hO' x'') := by
  have hιeq : ∀ (U : W'.Opens) (y : Γ((ii'.ker.comap r).sheaf, U)),
      Scheme.Modules.Hom.app j.ker.sheafι U
        (Scheme.Modules.Hom.app
          (eqToHom (congrArg Scheme.IdealSheafData.sheaf
            (Scheme.IdealSheafData.ker_eq_comap_of_isPullback ii' cart).symm)) U y) =
      Scheme.Modules.Hom.app (ii'.ker.comap r).sheafι U y := by
    intro U y
    have h := congrArg (fun φ => Scheme.Modules.Hom.app φ U y)
      (Scheme.IdealSheafData.eqToHom_sheafιUnit
        (Scheme.IdealSheafData.ker_eq_comap_of_isPullback ii' cart).symm)
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.IdealSheafData.sheafιUnit_def] at h
    exact h
  refine ⟨Scheme.Modules.Hom.app
      (eqToHom (congrArg Scheme.IdealSheafData.sheaf
        (Scheme.IdealSheafData.ker_eq_comap_of_isPullback ii' cart).symm)) _
      ((ii'.ker.pullbackSheafHom r).app _
        (r.pullbackSectionsLE ii'.ker.sheaf V' (r ⁻¹ᵁ V') le_rfl x')), ?_, ?_⟩
  · have h2 := congrArg
      (fun φ => Scheme.Modules.Hom.app φ (r ⁻¹ᵁ V')
        (r.pullbackSectionsLE ii'.ker.sheaf V' (r ⁻¹ᵁ V') le_rfl x'))
      (Scheme.IdealSheafData.pullbackSheafHom_sheafι (I := ii'.ker) (g := r))
    repeat rw [Scheme.Modules.Hom.comp_app] at h2
    repeat rw [CategoryTheory.ConcreteCategory.comp_apply] at h2
    rw [Scheme.Hom.pullbackSectionsLE_naturality] at h2
    rw [hιeq]
    exact h2.trans (HodgeAtoms.pullbackObjUnitIso_pullbackSectionsLE r V' (r ⁻¹ᵁ V')
      le_rfl _)
  · have hcancel : ∀ (U : U'.Opens) (y : Γ((PB ii').obj ii'.ker.sheaf, U)),
        Scheme.Modules.Hom.app ii'.conormalObjIsoPullbackKer.hom U
          (Scheme.Modules.Hom.app ii'.conormalObjIsoPullbackKer.inv U y) = y := by
      intro U y
      exact congrArg (fun φ => Scheme.Modules.Hom.app φ U y)
        (Iso.inv_hom_id (self := ii'.conormalObjIsoPullbackKer))
    intro O hO hO'
    have hcart : conormalCartesianMap cart =
        (PB g).map ii'.conormalObjIsoPullbackKer.hom ≫
          (Scheme.Modules.pullbackComp g ii').hom.app ii'.ker.sheaf ≫
          (Scheme.Modules.pullbackCongr cart.w.symm).hom.app ii'.ker.sheaf ≫
          (Scheme.Modules.pullbackComp j r).inv.app ii'.ker.sheaf ≫
          (PB j).map (ii'.ker.pullbackSheafHom r ≫
            eqToHom (congrArg Scheme.IdealSheafData.sheaf
              (Scheme.IdealSheafData.ker_eq_comap_of_isPullback ii' cart).symm)) ≫
          j.conormalObjIsoPullbackKer.inv := rfl
    rw [hcart]
    repeat rw [Scheme.Modules.Hom.comp_app]
    repeat rw [CategoryTheory.ConcreteCategory.comp_apply]
    rw [Scheme.Hom.pullbackSectionsLE_naturality, hcancel]
    have step1 : Scheme.Modules.Hom.app
          ((Scheme.Modules.pullbackComp g ii').hom.app ii'.ker.sheaf) O
          (g.pullbackSectionsLE ((PB ii').obj ii'.ker.sheaf) (ii' ⁻¹ᵁ V') O hO
            (ii'.pullbackSectionsLE ii'.ker.sheaf V' (ii' ⁻¹ᵁ V') le_rfl x')) =
        (g ≫ ii').pullbackSectionsLE ii'.ker.sheaf V' O _ x' :=
      Scheme.Hom.pullbackSectionsLE_comp_hom ii' ii'.ker.sheaf V' g (ii' ⁻¹ᵁ V')
        le_rfl hO x'
    erw [step1]
    have step2 : Scheme.Modules.Hom.app
          ((Scheme.Modules.pullbackCongr cart.w.symm).hom.app ii'.ker.sheaf) O
          ((g ≫ ii').pullbackSectionsLE ii'.ker.sheaf V' O _ x') =
        (j ≫ r).pullbackSectionsLE ii'.ker.sheaf V' O _ x' :=
      Scheme.Hom.pullbackSectionsLE_congr (g ≫ ii') ii'.ker.sheaf V' O
        (by simpa [Scheme.Hom.comp_preimage] using hO) cart.w.symm x'
    erw [step2]
    have step3 : Scheme.Modules.Hom.app
          ((Scheme.Modules.pullbackComp j r).inv.app ii'.ker.sheaf) O
          ((j ≫ r).pullbackSectionsLE ii'.ker.sheaf V' O _ x') =
        j.pullbackSectionsLE ((PB r).obj ii'.ker.sheaf) (r ⁻¹ᵁ V') O hO'
          (r.pullbackSectionsLE ii'.ker.sheaf V' (r ⁻¹ᵁ V') le_rfl x') :=
      Scheme.Hom.pullbackSectionsLE_comp r ii'.ker.sheaf V' j (r ⁻¹ᵁ V') le_rfl hO' x'
    erw [step3]
    have step4 : Scheme.Modules.Hom.app
          ((PB j).map (ii'.ker.pullbackSheafHom r ≫
            eqToHom (congrArg Scheme.IdealSheafData.sheaf
              (Scheme.IdealSheafData.ker_eq_comap_of_isPullback ii' cart).symm))) O
          (j.pullbackSectionsLE ((PB r).obj ii'.ker.sheaf) (r ⁻¹ᵁ V') O hO'
            (r.pullbackSectionsLE ii'.ker.sheaf V' (r ⁻¹ᵁ V') le_rfl x')) =
        j.pullbackSectionsLE j.ker.sheaf (r ⁻¹ᵁ V') O hO'
          ((ii'.ker.pullbackSheafHom r ≫
            eqToHom (congrArg Scheme.IdealSheafData.sheaf
              (Scheme.IdealSheafData.ker_eq_comap_of_isPullback ii' cart).symm)).app _
            (r.pullbackSectionsLE ii'.ker.sheaf V' (r ⁻¹ᵁ V') le_rfl x')) :=
      Scheme.Hom.pullbackSectionsLE_naturality j ((PB r).obj ii'.ker.sheaf) (r ⁻¹ᵁ V')
        O hO' _ _
    erw [step4]
    exact rfl

set_option backward.isDefEq.respectTransparency false in
/-- Section formula for the ordinary conormal differential. -/
theorem ordinaryConormalDifferential_app_pullbackSections
    {R : CommRingCat.{u}} {W Y : Scheme.{u}} [hW : W.Over (Spec R)]
    (j : Y ⟶ W) [IsClosedImmersion j] (V : W.Opens) (x : Γ(j.ker.sheaf, V)) :
    Scheme.Modules.Hom.app (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := R) j)).choose
        (j ⁻¹ᵁ V)
        (Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv _
          (j.pullbackSections j.ker.sheaf V x)) =
      j.pullbackSections (W.relativeDifferentials R) V
        ((W.universalDerivation R).d (Scheme.Modules.Hom.app j.ker.sheafι V x)) := by
  have hspec := (existsOrdinaryConormalDifferential (R := R) j).exists.choose_spec V x
  dsimp only at hspec
  rw [CategoryTheory.Adjunction.homEquiv_apply] at hspec
  repeat rw [Scheme.Modules.Hom.comp_app] at hspec
  repeat rw [CategoryTheory.ConcreteCategory.comp_apply] at hspec
  repeat rw [Scheme.Modules.pushforward_map_app] at hspec
  repeat rw [Scheme.Modules.Hom.comp_app] at hspec
  repeat rw [CategoryTheory.ConcreteCategory.comp_apply] at hspec
  repeat rw [Scheme.Hom.pullbackSections_apply]
  exact hspec

set_option backward.isDefEq.respectTransparency false in
/-- The diagonal conormal identification on a local section `a` over an open of an affine
scheme over `Spec R`. -/
theorem affineDiagonalConormalIso_hom_app_local
    {R : CommRingCat.{u}} {W : Scheme.{u}} [IsAffine W] (σ : W ⟶ Spec R)
    [hW : W.Over (Spec R)]
    (eDiag : W.relativeDifferentials R ≅ (pullback.diagonal σ).conormal.obj)
    (heDiag : ∀ (a : Γ(W, ⊤)) (z : Γ((pullback.diagonal σ).ker.sheaf, ⊤)),
      (pullback.diagonal σ).ker.sheafι.app ⊤ z =
          (pullback.snd σ σ).appTop a - (pullback.fst σ σ).appTop a →
      eDiag.hom.app ⊤ ((W.universalDerivation R).d a) =
        Scheme.Modules.Hom.app (pullback.diagonal σ).conormalObjIsoPullbackKer.inv ⊤
          ((pullback.diagonal σ).pullbackSectionsLE (pullback.diagonal σ).ker.sheaf
            ⊤ ⊤ (by simp) z))
    (V : W.Opens) (a : Γ(W, V)) :
    ∃ z : Γ((pullback.diagonal σ).ker.sheaf,
        (pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)),
      (pullback.diagonal σ).ker.sheafι.app _ z =
        (pullback.snd σ σ).appLE V _ (by exact inf_le_left) a -
          (pullback.fst σ σ).appLE V _ (by exact inf_le_right) a ∧
      eDiag.hom.app V ((W.universalDerivation R).d a) =
        Scheme.Modules.Hom.app (pullback.diagonal σ).conormalObjIsoPullbackKer.inv V
          ((pullback.diagonal σ).pullbackSectionsLE (pullback.diagonal σ).ker.sheaf
            _ V (by
              rw [AlgebraicGeometry.Scheme.Hom.preimage_inf,
                ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
                pullback.diagonal_snd, pullback.diagonal_fst]
              simp) z) := by
  have hOdiag_snd : ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) ≤
      pullback.snd σ σ ⁻¹ᵁ V := inf_le_left
  have hOdiag_fst : ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) ≤
      pullback.fst σ σ ⁻¹ᵁ V := inf_le_right
  have hmem : (pullback.snd σ σ).appLE V
        ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) hOdiag_snd a -
        (pullback.fst σ σ).appLE V
          ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) hOdiag_fst a ∈
      (pullback.diagonal σ).ker.sections
        ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) := by
    rw [Scheme.Hom.mem_ker_sections_iff]
    simp only [map_sub]
    have key : ∀ (F : pullback σ σ ⟶ W), pullback.diagonal σ ≫ F = 𝟙 W →
        ∀ e : V ≤ (pullback.diagonal σ) ⁻¹ᵁ (F ⁻¹ᵁ V),
          (pullback.diagonal σ).appLE (F ⁻¹ᵁ V) V e (F.appLE V (F ⁻¹ᵁ V) le_rfl a) = a := by
      intro F hF e
      have h2 : Scheme.Hom.appLE (pullback.diagonal σ ≫ F) V V (e.trans le_rfl) =
          Scheme.Hom.appLE (𝟙 W) V V le_rfl := by
        congr 1
      rw [← CategoryTheory.ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE, h2]
      erw [← Scheme.Hom.app_eq_appLE]
      simp only [Scheme.Hom.id_app, CategoryTheory.ConcreteCategory.id_apply]
    have e1proof : V ≤ (pullback.diagonal σ) ⁻¹ᵁ (pullback.snd σ σ ⁻¹ᵁ V) := by
      rw [← Scheme.Hom.comp_preimage, pullback.diagonal_snd, Scheme.Hom.id_preimage]
    have e1le : ((pullback.diagonal σ) ⁻¹ᵁ
          ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V))) ≤ V :=
      (Set.preimage_mono (f := (pullback.diagonal σ).base)
        (show ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) ≤
          pullback.snd σ σ ⁻¹ᵁ V from inf_le_left)).trans
        (@le_of_eq (TopologicalSpace.Opens W) _ _ _ (show (pullback.diagonal σ) ⁻¹ᵁ (pullback.snd σ σ ⁻¹ᵁ V) = V by
          rw [← Scheme.Hom.comp_preimage, pullback.diagonal_snd, Scheme.Hom.id_preimage]))
    have e2proof : V ≤ (pullback.diagonal σ) ⁻¹ᵁ (pullback.fst σ σ ⁻¹ᵁ V) := by
      rw [← Scheme.Hom.comp_preimage, pullback.diagonal_fst, Scheme.Hom.id_preimage]
    have e2le : ((pullback.diagonal σ) ⁻¹ᵁ
          ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V))) ≤ V :=
      (Set.preimage_mono (f := (pullback.diagonal σ).base)
        (show ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) ≤
          pullback.fst σ σ ⁻¹ᵁ V from inf_le_right)).trans
        (@le_of_eq (TopologicalSpace.Opens W) _ _ _ (show (pullback.diagonal σ) ⁻¹ᵁ (pullback.fst σ σ ⁻¹ᵁ V) = V by
          rw [← Scheme.Hom.comp_preimage, pullback.diagonal_fst, Scheme.Hom.id_preimage]))
    have key1 := key (pullback.snd σ σ) (pullback.diagonal_snd σ) e1proof
    have key2 := key (pullback.fst σ σ) (pullback.diagonal_fst σ) e2proof
    have e1 : (pullback.diagonal σ).app _
          ((pullback.snd σ σ).appLE V _ hOdiag_snd a) =
        W.presheaf.map (homOfLE e1le).op a := by
      have h2 : Scheme.Hom.appLE (pullback.diagonal σ ≫ pullback.snd σ σ) V
            ((pullback.diagonal σ) ⁻¹ᵁ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)))
            (le_trans le_rfl ((TopologicalSpace.Opens.map (pullback.diagonal σ).base).map
              (homOfLE hOdiag_snd)).le) =
          Scheme.Hom.appLE (𝟙 W) V
            ((pullback.diagonal σ) ⁻¹ᵁ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)))
            ((Set.preimage_mono (f := (pullback.diagonal σ).base) hOdiag_snd).trans
              (@le_of_eq (TopologicalSpace.Opens W) _ _ _
                (show (pullback.diagonal σ) ⁻¹ᵁ (pullback.snd σ σ ⁻¹ᵁ V) =
                  (𝟙 W) ⁻¹ᵁ V by
                  rw [← Scheme.Hom.comp_preimage, pullback.diagonal_snd]))) := by
        congr 1
        exact pullback.diagonal_snd σ
      rw [Scheme.Hom.app_eq_appLE, ← CategoryTheory.ConcreteCategory.comp_apply,
        Scheme.Hom.appLE_comp_appLE, h2]
      simp only [Scheme.Hom.appLE, Scheme.Hom.id_app, Scheme.Hom.id_preimage,
        CategoryTheory.ConcreteCategory.comp_apply, CategoryTheory.ConcreteCategory.id_apply,
        Functor.map_id]
    have e2 : (pullback.diagonal σ).app _
          ((pullback.fst σ σ).appLE V _ hOdiag_fst a) =
        W.presheaf.map (homOfLE e2le).op a := by
      have h2 : Scheme.Hom.appLE (pullback.diagonal σ ≫ pullback.fst σ σ) V
            ((pullback.diagonal σ) ⁻¹ᵁ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)))
            (le_trans le_rfl ((TopologicalSpace.Opens.map (pullback.diagonal σ).base).map
              (homOfLE hOdiag_fst)).le) =
          Scheme.Hom.appLE (𝟙 W) V
            ((pullback.diagonal σ) ⁻¹ᵁ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)))
            ((Set.preimage_mono (f := (pullback.diagonal σ).base) hOdiag_fst).trans
              (@le_of_eq (TopologicalSpace.Opens W) _ _ _
                (show (pullback.diagonal σ) ⁻¹ᵁ (pullback.fst σ σ ⁻¹ᵁ V) =
                  (𝟙 W) ⁻¹ᵁ V by
                  rw [← Scheme.Hom.comp_preimage, pullback.diagonal_fst]))) := by
        congr 1
        exact pullback.diagonal_fst σ
      rw [Scheme.Hom.app_eq_appLE, ← CategoryTheory.ConcreteCategory.comp_apply,
        Scheme.Hom.appLE_comp_appLE, h2]
      simp only [Scheme.Hom.appLE, Scheme.Hom.id_app, Scheme.Hom.id_preimage,
        CategoryTheory.ConcreteCategory.comp_apply, CategoryTheory.ConcreteCategory.id_apply,
        Functor.map_id]
    rw [e1, e2]
    simp only [show (pullback.diagonal σ) ⁻¹ᵁ (pullback.snd σ σ ⁻¹ᵁ V) = V by
        rw [← Scheme.Hom.comp_preimage, pullback.diagonal_snd, Scheme.Hom.id_preimage],
      show (pullback.diagonal σ) ⁻¹ᵁ (pullback.fst σ σ ⁻¹ᵁ V) = V by
        rw [← Scheme.Hom.comp_preimage, pullback.diagonal_fst, Scheme.Hom.id_preimage]]
    exact sub_self _
  refine ⟨(pullback.diagonal σ).ker.sectionMk _ hmem,
    Scheme.IdealSheafData.sheafι_app_sectionMk _ _ hmem, ?_⟩
  have hsec_ext : ∀ {M : W.Modules} {s t : Γ(M, V)},
      (∀ (g : Γ(W, ⊤)) (hg : W.basicOpen g ≤ V),
        M.presheaf.map (homOfLE hg).op s = M.presheaf.map (homOfLE hg).op t) → s = t := by
    intro M s t h
    refine TopCat.Presheaf.IsSheaf.section_ext M.isSheaf fun x hx ↦ ?_
    obtain ⟨_, ⟨g, rfl⟩, hxg, hgV⟩ :=
      (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen W)) hx
    exact ⟨_, hgV, hxg, h g hgV⟩
  apply hsec_ext
  intro g hg
  obtain ⟨⟨α, β⟩, hαβ⟩ := IsLocalization.surj (Submonoid.powers g)
    (W.presheaf.map (homOfLE hg).op a)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, g ^ k = β.val := β.2
  have halg : ∀ x : Γ(W, ⊤), algebraMap Γ(W, ⊤) Γ(W, W.basicOpen g) x =
      W.presheaf.map (homOfLE le_top).op x := fun x => rfl
  have hkα : (W.presheaf.map (homOfLE hg).op a) *
        (W.presheaf.map (homOfLE le_top).op (g ^ k)) =
      W.presheaf.map (homOfLE le_top).op α := by
    have h := hαβ
    rw [halg, halg, ← hk] at h
    exact h
  obtain ⟨zα, hzα⟩ := affineDiagonalConormalDifferenceSection R σ α
  obtain ⟨zg, hzg⟩ := affineDiagonalConormalDifferenceSection R σ (g ^ k)
  have hle : ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g))) ≤
      ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) :=
    inf_le_inf (Set.preimage_mono hg) (Set.preimage_mono hg)
  have hOdiagUg_snd : ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓
        (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g))) ≤
      pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g) := inf_le_left
  have hOdiagUg_fst : ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓
        (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g))) ≤
      pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g) := inf_le_right
  have hnat : ∀ (F : pullback σ σ ⟶ W) (i : op V ⟶ op (W.basicOpen g)) (t : Γ(W, V)),
      F.app (W.basicOpen g) ((W.presheaf.map i) t) =
        ((pullback σ σ).presheaf.map ((TopologicalSpace.Opens.map F.base).map i.unop).op)
          (F.app V t) := by
    intro F i t
    have h := congrFun (congrArg DFunLike.coe
      (congrArg ConcreteCategory.hom (Scheme.Hom.naturality (f := F) i))) t
    simpa only [CategoryTheory.ConcreteCategory.comp_apply] using h
  have hnatTop : ∀ (F : pullback σ σ ⟶ W) (t : Γ(W, ⊤)),
      F.app (W.basicOpen g) ((W.presheaf.map (homOfLE le_top).op) t) =
        ((pullback σ σ).presheaf.map
          ((TopologicalSpace.Opens.map F.base).map
            (homOfLE (le_top : W.basicOpen g ≤ ⊤)).op.unop).op)
          (F.app ⊤ t) := by
    intro F t
    have h := congrFun (congrArg DFunLike.coe
      (congrArg ConcreteCategory.hom
        (Scheme.Hom.naturality (f := F)
          (homOfLE (le_top : W.basicOpen g ≤ ⊤)).op))) t
    simpa only [CategoryTheory.ConcreteCategory.comp_apply] using h
  have hzdiagιUg : (pullback.diagonal σ).ker.sheafι.app _
        ((pullback.diagonal σ).ker.sheaf.presheaf.map (homOfLE hle).op
          ((pullback.diagonal σ).ker.sectionMk _ hmem)) =
      (pullback.snd σ σ).appLE (W.basicOpen g) ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g))) hOdiagUg_snd (W.presheaf.map (homOfLE hg).op a) -
        (pullback.fst σ σ).appLE (W.basicOpen g) ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g))) hOdiagUg_fst (W.presheaf.map (homOfLE hg).op a) := by
    have e1 : (pullback.diagonal σ).ker.sheafι.app _
          ((pullback.diagonal σ).ker.sheaf.presheaf.map (homOfLE hle).op
            ((pullback.diagonal σ).ker.sectionMk _ hmem)) =
        ((pullback σ σ).presheaf.map (homOfLE hle).op)
          ((pullback.diagonal σ).ker.sheafι.app _
            ((pullback.diagonal σ).ker.sectionMk _ hmem)) :=
      PresheafOfModules.naturality_apply (pullback.diagonal σ).ker.sheafι.val
        (homOfLE hle).op _
    rw [e1, Scheme.IdealSheafData.sheafι_app_sectionMk]
    simp only [map_sub, Scheme.Hom.appLE_map, Scheme.Hom.appLE,
      CategoryTheory.ConcreteCategory.comp_apply]
    rw [hnat (pullback.snd σ σ) (homOfLE hg).op a, hnat (pullback.fst σ σ) (homOfLE hg).op a]
    simp only [← CategoryTheory.ConcreteCategory.comp_apply, ← Functor.map_comp,
      CategoryTheory.Category.assoc]
    congr 1 <;> congr 1
  have heαUg : eDiag.hom.app (W.basicOpen g)
        ((W.universalDerivation R).d (W.presheaf.map (homOfLE le_top).op α)) =
      Scheme.Modules.Hom.app (pullback.diagonal σ).conormalObjIsoPullbackKer.inv
        (W.basicOpen g)
        ((pullback.diagonal σ).pullbackSectionsLE (pullback.diagonal σ).ker.sheaf ⊤
          (W.basicOpen g) (by simp)
          ((pullback.diagonal σ).ker.sheaf.presheaf.map
            (homOfLE le_top).op zα)) := by
    have h1 := heDiag α zα hzα
    rw [(W.universalDerivation R).d_map]
    erw [PresheafOfModules.naturality_apply eDiag.hom.val (homOfLE le_top).op]
    erw [h1]
    erw [← PresheafOfModules.naturality_apply
      (pullback.diagonal σ).conormalObjIsoPullbackKer.inv.val (homOfLE le_top).op,
      Scheme.Hom.presheaf_map_pullbackSectionsLE]
    erw [← Scheme.Hom.pullbackSectionsLE_map (pullback.diagonal σ)
      (pullback.diagonal σ).ker.sheaf ⊤ (W.basicOpen g) _ (homOfLE le_top) _ zα]
    rfl
  have hegUg : eDiag.hom.app (W.basicOpen g)
        ((W.universalDerivation R).d (W.presheaf.map (homOfLE le_top).op (g ^ k))) =
      Scheme.Modules.Hom.app (pullback.diagonal σ).conormalObjIsoPullbackKer.inv
        (W.basicOpen g)
        ((pullback.diagonal σ).pullbackSectionsLE (pullback.diagonal σ).ker.sheaf ⊤
          (W.basicOpen g) (by simp)
          ((pullback.diagonal σ).ker.sheaf.presheaf.map
            (homOfLE le_top).op zg)) := by
    have h1 := heDiag (g ^ k) zg hzg
    rw [(W.universalDerivation R).d_map]
    erw [PresheafOfModules.naturality_apply eDiag.hom.val (homOfLE le_top).op]
    erw [h1]
    erw [← PresheafOfModules.naturality_apply
      (pullback.diagonal σ).conormalObjIsoPullbackKer.inv.val (homOfLE le_top).op,
      Scheme.Hom.presheaf_map_pullbackSectionsLE]
    erw [← Scheme.Hom.pullbackSectionsLE_map (pullback.diagonal σ)
      (pullback.diagonal σ).ker.sheaf ⊤ (W.basicOpen g) _ (homOfLE le_top) _ zg]
    rfl
  have hv : (PB (pullback.diagonal σ)).map
      ((pullback.diagonal σ).ker ^ 2 |>.sheafHomOfLE
        ((pullback.diagonal σ).ker.pow_le_self (by decide))) = 0 := by
    have hvsub : (PB (pullback.diagonal σ).ker.subschemeι).map
        ((pullback.diagonal σ).ker ^ 2 |>.sheafHomOfLE
          ((pullback.diagonal σ).ker.pow_le_self (by decide))) = 0 := by
      apply Scheme.Modules.pullback_hom_ext
      intro U s
      rw [Scheme.Hom.pullbackSections_naturality]
      have hmem2 : (pullback.diagonal σ).ker.sheafι.app U
            (((pullback.diagonal σ).ker ^ 2 |>.sheafHomOfLE
              ((pullback.diagonal σ).ker.pow_le_self (by decide))).app U s) ∈
          ((pullback.diagonal σ).ker * (pullback.diagonal σ).ker).sections U := by
        rw [← pow_two, Scheme.IdealSheafData.sheafι_app_sheafHomOfLE_app]
        exact Scheme.IdealSheafData.sheafι_app_mem _ _ _
      have hz := ((pullback.diagonal σ).ker.pullbackSections_sheaf_eq_zero_iff
        (pullback.diagonal σ).ker (((pullback.diagonal σ).ker ^ 2 |>.sheafHomOfLE
          ((pullback.diagonal σ).ker.pow_le_self (by decide))).app U s)).2 hmem2
      simpa using hz
    have hdiag : (asIso (pullback.diagonal σ).toImage).hom ≫
        (pullback.diagonal σ).ker.subschemeι = pullback.diagonal σ :=
      (pullback.diagonal σ).toImage_imageι
    have h := Stacks.AlgebraicGeometry.Scheme.Modules.pullback_map_eq_zero_of_comp
      (asIso (pullback.diagonal σ).toImage).hom
      (pullback.diagonal σ).ker.subschemeι _ hvsub
    rwa [hdiag] at h
  have hw : (pullback.fst σ σ).appLE (W.basicOpen g) ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g))) hOdiagUg_fst
          (W.presheaf.map (homOfLE le_top).op (g ^ k)) •
        ((pullback.diagonal σ).ker.sheaf.presheaf.map (homOfLE hle).op
          ((pullback.diagonal σ).ker.sectionMk _ hmem)) +
      (pullback.fst σ σ).appLE (W.basicOpen g) ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g))) hOdiagUg_fst
          (W.presheaf.map (homOfLE hg).op a) •
        ((pullback.diagonal σ).ker.sheaf.presheaf.map (homOfLE le_top).op zg) =
      ((pullback.diagonal σ).ker ^ 2 |>.sheafHomOfLE
        ((pullback.diagonal σ).ker.pow_le_self (by decide))).app _
        (((pullback.diagonal σ).ker ^ 2).sectionMk
          (-(HMul.hMul (α := Γ((pullback σ σ), ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g))))) (β := Γ((pullback σ σ), ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g))))) (γ := Γ((pullback σ σ), ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g)))))
              ((pullback.diagonal σ).ker.sheafι.app _
                ((pullback.diagonal σ).ker.sheaf.presheaf.map (homOfLE hle).op
                  ((pullback.diagonal σ).ker.sectionMk _ hmem)))
              ((pullback.diagonal σ).ker.sheafι.app _
                ((pullback.diagonal σ).ker.sheaf.presheaf.map (homOfLE le_top).op zg))))
          (by
            apply neg_mem
            rw [pow_two]
            refine ((pullback.diagonal σ).ker * (pullback.diagonal σ).ker).mem_sections_of_forall_exists
              fun x hx => ?_
            obtain ⟨_, ⟨V', hV', rfl⟩, hxV, hVU⟩ :=
              (pullback σ σ).isBasis_affineOpens.exists_subset_of_mem_open hx
                (TopologicalSpace.Opens.isOpen _)
            refine ⟨V', homOfLE hVU, hxV, ?_⟩
            rw [map_mul,
              ((pullback.diagonal σ).ker * (pullback.diagonal σ).ker).sections_eq_ideal ⟨V', hV'⟩,
              Scheme.IdealSheafData.ideal_mul]
            refine Ideal.mul_mem_mul ?_ ?_
            · rw [← (pullback.diagonal σ).ker.sections_eq_ideal ⟨V', hV'⟩]
              exact (pullback.diagonal σ).ker.map_mem_sections (homOfLE hVU)
                (Scheme.IdealSheafData.sheafι_app_mem _ _ _)
            · rw [← (pullback.diagonal σ).ker.sections_eq_ideal ⟨V', hV'⟩]
              exact (pullback.diagonal σ).ker.map_mem_sections (homOfLE hVU)
                (Scheme.IdealSheafData.sheafι_app_mem _ _ _))) +
        ((pullback.diagonal σ).ker.sheaf.presheaf.map (homOfLE le_top).op zα) := by
    apply (pullback.diagonal σ).ker.sheafι_app_injective
    simp only [map_add, Scheme.IdealSheafData.sheafι_app_sheafHomOfLE_app,
      Scheme.IdealSheafData.sheafι_app_sectionMk]
    have hιzg : (pullback.diagonal σ).ker.sheafι.app _
          ((pullback.diagonal σ).ker.sheaf.presheaf.map (homOfLE le_top).op zg) =
        (pullback.snd σ σ).appLE (W.basicOpen g) ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g))) hOdiagUg_snd
            (W.presheaf.map (homOfLE le_top).op (g ^ k)) -
          (pullback.fst σ σ).appLE (W.basicOpen g) ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g))) hOdiagUg_fst
            (W.presheaf.map (homOfLE le_top).op (g ^ k)) := by
      have hnatι := PresheafOfModules.naturality_apply (pullback.diagonal σ).ker.sheafι.val
        (homOfLE (le_top : ((pullback.snd σ σ ⁻¹ᵁ W.basicOpen g) ⊓
          (pullback.fst σ σ ⁻¹ᵁ W.basicOpen g)) ≤ ⊤)).op zg
      erw [hzg] at hnatι
      simp only [map_sub] at hnatι
      erw [hnatι]
      show (ConcreteCategory.hom ((pullback σ σ).presheaf.map
            (homOfLE (le_top : ((pullback.snd σ σ ⁻¹ᵁ W.basicOpen g) ⊓
          (pullback.fst σ σ ⁻¹ᵁ W.basicOpen g)) ≤ ⊤)).op))
          ((ConcreteCategory.hom (pullback.snd σ σ).appTop) (g ^ k)) -
        (ConcreteCategory.hom ((pullback σ σ).presheaf.map
            (homOfLE (le_top : ((pullback.snd σ σ ⁻¹ᵁ W.basicOpen g) ⊓
          (pullback.fst σ σ ⁻¹ᵁ W.basicOpen g)) ≤ ⊤)).op))
          ((ConcreteCategory.hom (pullback.fst σ σ).appTop) (g ^ k)) =
        (pullback.snd σ σ).appLE (W.basicOpen g)
            ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g)))
            hOdiagUg_snd (W.presheaf.map (homOfLE le_top).op (g ^ k)) -
          (pullback.fst σ σ).appLE (W.basicOpen g)
            ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g)))
            hOdiagUg_fst (W.presheaf.map (homOfLE le_top).op (g ^ k))
      congr 1
      · rw [Scheme.Hom.appLE]
        simp only [CategoryTheory.ConcreteCategory.comp_apply]
        rw [hnatTop (pullback.snd σ σ) (g ^ k)]
        simp only [← CategoryTheory.ConcreteCategory.comp_apply, CategoryTheory.Category.assoc,
          ← Functor.map_comp, Scheme.Hom.appTop]
        congr 1
      · rw [Scheme.Hom.appLE]
        simp only [CategoryTheory.ConcreteCategory.comp_apply]
        rw [hnatTop (pullback.fst σ σ) (g ^ k)]
        simp only [← CategoryTheory.ConcreteCategory.comp_apply, CategoryTheory.Category.assoc,
          ← Functor.map_comp, Scheme.Hom.appTop]
        congr 1
    have hιzα : (pullback.diagonal σ).ker.sheafι.app _
          ((pullback.diagonal σ).ker.sheaf.presheaf.map (homOfLE le_top).op zα) =
        (pullback.snd σ σ).appLE (W.basicOpen g) ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g))) hOdiagUg_snd
            (W.presheaf.map (homOfLE le_top).op α) -
          (pullback.fst σ σ).appLE (W.basicOpen g) ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g))) hOdiagUg_fst
            (W.presheaf.map (homOfLE le_top).op α) := by
      have hnatι := PresheafOfModules.naturality_apply (pullback.diagonal σ).ker.sheafι.val
        (homOfLE (le_top : ((pullback.snd σ σ ⁻¹ᵁ W.basicOpen g) ⊓
          (pullback.fst σ σ ⁻¹ᵁ W.basicOpen g)) ≤ ⊤)).op zα
      erw [hzα] at hnatι
      simp only [map_sub] at hnatι
      erw [hnatι]
      show (ConcreteCategory.hom ((pullback σ σ).presheaf.map
            (homOfLE (le_top : ((pullback.snd σ σ ⁻¹ᵁ W.basicOpen g) ⊓
          (pullback.fst σ σ ⁻¹ᵁ W.basicOpen g)) ≤ ⊤)).op))
          ((ConcreteCategory.hom (pullback.snd σ σ).appTop) α) -
        (ConcreteCategory.hom ((pullback σ σ).presheaf.map
            (homOfLE (le_top : ((pullback.snd σ σ ⁻¹ᵁ W.basicOpen g) ⊓
          (pullback.fst σ σ ⁻¹ᵁ W.basicOpen g)) ≤ ⊤)).op))
          ((ConcreteCategory.hom (pullback.fst σ σ).appTop) α) =
        (pullback.snd σ σ).appLE (W.basicOpen g)
            ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g)))
            hOdiagUg_snd (W.presheaf.map (homOfLE le_top).op α) -
          (pullback.fst σ σ).appLE (W.basicOpen g)
            ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g)))
            hOdiagUg_fst (W.presheaf.map (homOfLE le_top).op α)
      congr 1
      · rw [Scheme.Hom.appLE]
        simp only [CategoryTheory.ConcreteCategory.comp_apply]
        rw [hnatTop (pullback.snd σ σ) α]
        simp only [← CategoryTheory.ConcreteCategory.comp_apply, CategoryTheory.Category.assoc,
          ← Functor.map_comp, Scheme.Hom.appTop]
        congr 1
      · rw [Scheme.Hom.appLE]
        simp only [CategoryTheory.ConcreteCategory.comp_apply]
        rw [hnatTop (pullback.fst σ σ) α]
        simp only [← CategoryTheory.ConcreteCategory.comp_apply, CategoryTheory.Category.assoc,
          ← Functor.map_comp, Scheme.Hom.appTop]
        congr 1
    simp only [map_add, Scheme.Modules.Hom.app_smul, hzdiagιUg, hιzg, hιzα, smul_eq_mul]
    rw [← hkα]
    simp only [map_mul]
    set X0 := (pullback.fst σ σ).appLE (W.basicOpen g)
      ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g)))
      hOdiagUg_fst (W.presheaf.map (homOfLE le_top).op (g ^ k)) with hX0
    set Y0 := (pullback.snd σ σ).appLE (W.basicOpen g)
      ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g)))
      hOdiagUg_snd (W.presheaf.map (homOfLE hg).op a) with hY0
    set Z0 := (pullback.fst σ σ).appLE (W.basicOpen g)
      ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g)))
      hOdiagUg_fst (W.presheaf.map (homOfLE hg).op a) with hZ0
    set W0 := (pullback.snd σ σ).appLE (W.basicOpen g)
      ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g)))
      hOdiagUg_snd (W.presheaf.map (homOfLE le_top).op (g ^ k)) with hW0
    simp only [mul_sub, sub_mul]
    rw [mul_comm Z0 X0, mul_comm Y0 X0]
    abel
  have hdiagpull : (pullback.diagonal σ).pullbackSectionsLE
        (pullback.diagonal σ).ker.sheaf ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g))) (W.basicOpen g) (by rw [AlgebraicGeometry.Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.diagonal_snd, pullback.diagonal_fst]; simp)
        ((pullback.fst σ σ).appLE (W.basicOpen g) ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g))) hOdiagUg_fst
            (W.presheaf.map (homOfLE le_top).op (g ^ k)) •
          ((pullback.diagonal σ).ker.sheaf.presheaf.map (homOfLE hle).op
            ((pullback.diagonal σ).ker.sectionMk _ hmem)) +
          (pullback.fst σ σ).appLE (W.basicOpen g) ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g))) hOdiagUg_fst
            (W.presheaf.map (homOfLE hg).op a) •
          ((pullback.diagonal σ).ker.sheaf.presheaf.map (homOfLE le_top).op zg)) =
      (pullback.diagonal σ).pullbackSectionsLE (pullback.diagonal σ).ker.sheaf ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g)))
        (W.basicOpen g) (by rw [AlgebraicGeometry.Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.diagonal_snd, pullback.diagonal_fst]; simp)
        ((pullback.diagonal σ).ker.sheaf.presheaf.map
          (homOfLE (le_top : ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g))) ≤ ⊤)).op zα) := by
    have hz0 : (pullback.diagonal σ).pullbackSectionsLE
          (pullback.diagonal σ).ker.sheaf ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g))) (W.basicOpen g) (by rw [AlgebraicGeometry.Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.diagonal_snd, pullback.diagonal_fst]; simp)
          (((pullback.diagonal σ).ker ^ 2 |>.sheafHomOfLE
            ((pullback.diagonal σ).ker.pow_le_self (by decide))).app _
            (((pullback.diagonal σ).ker ^ 2).sectionMk
              (-(HMul.hMul (α := Γ((pullback σ σ), ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g))))) (β := Γ((pullback σ σ), ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g))))) (γ := Γ((pullback σ σ), ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g)))))
                  ((pullback.diagonal σ).ker.sheafι.app _
                    ((pullback.diagonal σ).ker.sheaf.presheaf.map (homOfLE hle).op
                      ((pullback.diagonal σ).ker.sectionMk _ hmem)))
                  ((pullback.diagonal σ).ker.sheafι.app _
                    ((pullback.diagonal σ).ker.sheaf.presheaf.map (homOfLE le_top).op zg))))
              (by
                apply neg_mem
                rw [pow_two]
                refine ((pullback.diagonal σ).ker * (pullback.diagonal σ).ker).mem_sections_of_forall_exists
                  fun x hx => ?_
                obtain ⟨_, ⟨V', hV', rfl⟩, hxV, hVU⟩ :=
                  (pullback σ σ).isBasis_affineOpens.exists_subset_of_mem_open hx
                    (TopologicalSpace.Opens.isOpen _)
                refine ⟨V', homOfLE hVU, hxV, ?_⟩
                rw [map_mul,
                  ((pullback.diagonal σ).ker * (pullback.diagonal σ).ker).sections_eq_ideal ⟨V', hV'⟩,
                  Scheme.IdealSheafData.ideal_mul]
                refine Ideal.mul_mem_mul ?_ ?_
                · rw [← (pullback.diagonal σ).ker.sections_eq_ideal ⟨V', hV'⟩]
                  exact (pullback.diagonal σ).ker.map_mem_sections (homOfLE hVU)
                    (Scheme.IdealSheafData.sheafι_app_mem _ _ _)
                · rw [← (pullback.diagonal σ).ker.sections_eq_ideal ⟨V', hV'⟩]
                  exact (pullback.diagonal σ).ker.map_mem_sections (homOfLE hVU)
                    (Scheme.IdealSheafData.sheafι_app_mem _ _ _)))) = 0 := by
      rw [← Scheme.Hom.pullbackSectionsLE_naturality, hv]
      simp
    rw [hw, map_add, hz0, zero_add]
  have eL : (pullback.diagonal σ).conormal.obj.val.map (homOfLE hg).op
        (eDiag.hom.app V ((W.universalDerivation R).d a)) =
      eDiag.hom.app (W.basicOpen g)
        ((W.universalDerivation R).d (W.presheaf.map (homOfLE hg).op a)) := by
    erw [← PresheafOfModules.naturality_apply eDiag.hom.val (homOfLE hg).op,
      ← (W.universalDerivation R).d_map]
    rfl
  have eR : (pullback.diagonal σ).conormal.obj.val.map (homOfLE hg).op
        (Scheme.Modules.Hom.app (pullback.diagonal σ).conormalObjIsoPullbackKer.inv V
          ((pullback.diagonal σ).pullbackSectionsLE (pullback.diagonal σ).ker.sheaf ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V))
            V (by rw [AlgebraicGeometry.Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.diagonal_snd, pullback.diagonal_fst]; simp) ((pullback.diagonal σ).ker.sectionMk _ hmem))) =
      Scheme.Modules.Hom.app (pullback.diagonal σ).conormalObjIsoPullbackKer.inv
        (W.basicOpen g)
        ((pullback.diagonal σ).pullbackSectionsLE (pullback.diagonal σ).ker.sheaf ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g)))
          (W.basicOpen g) (by rw [AlgebraicGeometry.Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.diagonal_snd, pullback.diagonal_fst]; simp)
          ((pullback.diagonal σ).ker.sheaf.presheaf.map (homOfLE hle).op
            ((pullback.diagonal σ).ker.sectionMk _ hmem))) := by
    erw [← PresheafOfModules.naturality_apply
      (pullback.diagonal σ).conormalObjIsoPullbackKer.inv.val (homOfLE hg).op,
      Scheme.Hom.presheaf_map_pullbackSectionsLE]
    erw [← Scheme.Hom.pullbackSectionsLE_map (pullback.diagonal σ)
      (pullback.diagonal σ).ker.sheaf _ (W.basicOpen g) _ (homOfLE hle) _ _]
    rfl
  erw [eL, eR]
  have hderiv : (W.universalDerivation R).d
        (W.presheaf.map (homOfLE (le_top : W.basicOpen g ≤ ⊤)).op α) =
      (W.presheaf.map (homOfLE hg).op a) •
          (W.universalDerivation R).d
            (W.presheaf.map (homOfLE (le_top : W.basicOpen g ≤ ⊤)).op (g ^ k)) +
        (W.presheaf.map (homOfLE (le_top : W.basicOpen g ≤ ⊤)).op (g ^ k)) •
          (W.universalDerivation R).d (W.presheaf.map (homOfLE hg).op a) := by
    rw [← hkα, (W.universalDerivation R).d_mul]
  have h2 : Scheme.Modules.Hom.app (pullback.diagonal σ).conormalObjIsoPullbackKer.inv
        (W.basicOpen g)
        ((pullback.diagonal σ).pullbackSectionsLE (pullback.diagonal σ).ker.sheaf (⊤ : (pullback σ σ).Opens)
          (W.basicOpen g) (by simp) ((pullback.diagonal σ).ker.sheaf.presheaf.map
            (homOfLE (le_top : (⊤ : (pullback σ σ).Opens) ≤ ⊤)).op zα)) =
      (W.presheaf.map (homOfLE hg).op a) •
          Scheme.Modules.Hom.app (pullback.diagonal σ).conormalObjIsoPullbackKer.inv
            (W.basicOpen g)
            ((pullback.diagonal σ).pullbackSectionsLE (pullback.diagonal σ).ker.sheaf (⊤ : (pullback σ σ).Opens)
              (W.basicOpen g) (by simp) ((pullback.diagonal σ).ker.sheaf.presheaf.map
                (homOfLE (le_top : (⊤ : (pullback σ σ).Opens) ≤ ⊤)).op zg)) +
        (W.presheaf.map (homOfLE (le_top : W.basicOpen g ≤ ⊤)).op (g ^ k)) •
          eDiag.hom.app (W.basicOpen g)
            ((W.universalDerivation R).d (W.presheaf.map (homOfLE hg).op a)) := by
    rw [← heαUg, hderiv, map_add, Scheme.Modules.Hom.app_smul,
      Scheme.Modules.Hom.app_smul, hegUg]
  have hdiagfst : ∀ t : Γ(W, W.basicOpen g),
      (pullback.diagonal σ).appLE ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g))) (W.basicOpen g)
          (by rw [AlgebraicGeometry.Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.diagonal_snd, pullback.diagonal_fst]; simp)
          ((pullback.fst σ σ).appLE (W.basicOpen g) ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g))) hOdiagUg_fst t) = t := by
    intro t
    have hmorph : Scheme.Hom.appLE (pullback.diagonal σ ≫ pullback.fst σ σ) (W.basicOpen g) (W.basicOpen g)
        (le_of_eq (show (pullback.diagonal σ ≫ pullback.fst σ σ) ⁻¹ᵁ (W.basicOpen g) = W.basicOpen g by
          rw [pullback.diagonal_fst, Scheme.Hom.id_preimage]).symm) =
        Scheme.Hom.appLE (𝟙 W) (W.basicOpen g) (W.basicOpen g) le_rfl := by
      congr 1
      exact pullback.diagonal_fst σ
    rw [← CategoryTheory.ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE]
    erw [hmorph]
    erw [← Scheme.Hom.app_eq_appLE]
    simp only [Scheme.Hom.id_app, CategoryTheory.ConcreteCategory.id_apply]
  have hsum : Scheme.Modules.Hom.app (pullback.diagonal σ).conormalObjIsoPullbackKer.inv
        (W.basicOpen g)
        ((pullback.diagonal σ).pullbackSectionsLE (pullback.diagonal σ).ker.sheaf ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g)))
          (W.basicOpen g) (by rw [AlgebraicGeometry.Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.diagonal_snd, pullback.diagonal_fst]; simp) ((pullback.diagonal σ).ker.sheaf.presheaf.map
            (homOfLE (le_top : ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g))) ≤ ⊤)).op zα)) =
      (W.presheaf.map (homOfLE (le_top : W.basicOpen g ≤ ⊤)).op (g ^ k)) •
          Scheme.Modules.Hom.app (pullback.diagonal σ).conormalObjIsoPullbackKer.inv
            (W.basicOpen g)
            ((pullback.diagonal σ).pullbackSectionsLE (pullback.diagonal σ).ker.sheaf ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g)))
              (W.basicOpen g) (by rw [AlgebraicGeometry.Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.diagonal_snd, pullback.diagonal_fst]; simp)
              ((pullback.diagonal σ).ker.sheaf.presheaf.map (homOfLE hle).op
                ((pullback.diagonal σ).ker.sectionMk _ hmem))) +
        (W.presheaf.map (homOfLE hg).op a) •
          Scheme.Modules.Hom.app (pullback.diagonal σ).conormalObjIsoPullbackKer.inv
            (W.basicOpen g)
            ((pullback.diagonal σ).pullbackSectionsLE (pullback.diagonal σ).ker.sheaf ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g)))
              (W.basicOpen g) (by rw [AlgebraicGeometry.Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.diagonal_snd, pullback.diagonal_fst]; simp) ((pullback.diagonal σ).ker.sheaf.presheaf.map
                (homOfLE (le_top : ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g))) ≤ ⊤)).op zg)) := by
    rw [← hdiagpull]
    simp only [map_add, map_smulₛₗ, Scheme.Modules.Hom.app_smul]
    simp only [← CategoryTheory.ConcreteCategory.comp_apply,
      ← AlgebraicGeometry.Scheme.Hom.appLE_comp_appLE, pullback.diagonal_fst]
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app, CategoryTheory.Category.id_comp,
      ← Functor.map_comp]
    congr 1
    · congr 1
      simp only [CategoryTheory.ConcreteCategory.comp_apply]
      show (pullback.diagonal σ).appLE _ (W.basicOpen g) _
          ((pullback.fst σ σ).appLE (W.basicOpen g) _ hOdiagUg_fst
            (W.presheaf.map (homOfLE le_top).op (g ^ k))) =
        W.presheaf.map (homOfLE le_top).op (g ^ k)
      exact hdiagfst _
    · congr 1
      simp only [CategoryTheory.ConcreteCategory.comp_apply]
      show (pullback.diagonal σ).appLE _ (W.basicOpen g) _
          ((pullback.fst σ σ).appLE (W.basicOpen g) _ hOdiagUg_fst
            (W.presheaf.map (homOfLE hg).op a)) =
        W.presheaf.map (homOfLE hg).op a
      exact hdiagfst _
  have hkey : (W.presheaf.map (homOfLE (le_top : W.basicOpen g ≤ ⊤)).op (g ^ k)) •
        eDiag.hom.app (W.basicOpen g)
          ((W.universalDerivation R).d (W.presheaf.map (homOfLE hg).op a)) =
      (W.presheaf.map (homOfLE (le_top : W.basicOpen g ≤ ⊤)).op (g ^ k)) •
        Scheme.Modules.Hom.app (pullback.diagonal σ).conormalObjIsoPullbackKer.inv
          (W.basicOpen g)
          ((pullback.diagonal σ).pullbackSectionsLE (pullback.diagonal σ).ker.sheaf ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g)))
            (W.basicOpen g) (by rw [AlgebraicGeometry.Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.diagonal_snd, pullback.diagonal_fst]; simp)
            ((pullback.diagonal σ).ker.sheaf.presheaf.map (homOfLE hle).op
              ((pullback.diagonal σ).ker.sectionMk _ hmem))) := by
    have hconv : ∀ t : Γ((pullback.diagonal σ).ker.sheaf, (⊤ : (pullback σ σ).Opens)),
        (pullback.diagonal σ).pullbackSectionsLE (pullback.diagonal σ).ker.sheaf (⊤ : (pullback σ σ).Opens)
          (W.basicOpen g) (by simp) ((pullback.diagonal σ).ker.sheaf.presheaf.map
            (homOfLE (le_top : (⊤ : (pullback σ σ).Opens) ≤ ⊤)).op t) =
        (pullback.diagonal σ).pullbackSectionsLE (pullback.diagonal σ).ker.sheaf ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g)))
          (W.basicOpen g) (by rw [AlgebraicGeometry.Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.diagonal_snd, pullback.diagonal_fst]; simp) ((pullback.diagonal σ).ker.sheaf.presheaf.map
            (homOfLE (le_top : ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g))) ≤ ⊤)).op t) := by
      intro t
      rw [Scheme.Hom.pullbackSectionsLE_map (pullback.diagonal σ)
        (pullback.diagonal σ).ker.sheaf (⊤ : (pullback σ σ).Opens) (W.basicOpen g) (by simp)
        (homOfLE (le_top : ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g))) ≤ ⊤)) (by rw [AlgebraicGeometry.Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.diagonal_snd, pullback.diagonal_fst]; simp) t]
      have hid : (homOfLE (le_top : (⊤ : (pullback σ σ).Opens) ≤ ⊤)).op =
          𝟙 (Opposite.op (⊤ : (pullback σ σ).Opens)) := Subsingleton.elim _ _
      simp only [hid, CategoryTheory.Functor.map_id,
        CategoryTheory.ConcreteCategory.id_apply]
    rw [hconv zα, hconv zg] at h2
    rw [hsum] at h2
    rw [add_comm ((W.presheaf.map (homOfLE (le_top : W.basicOpen g ≤ ⊤)).op (g ^ k)) •
      Scheme.Modules.Hom.app (pullback.diagonal σ).conormalObjIsoPullbackKer.inv
        (W.basicOpen g)
        ((pullback.diagonal σ).pullbackSectionsLE (pullback.diagonal σ).ker.sheaf ((pullback.snd σ σ ⁻¹ᵁ (W.basicOpen g)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (W.basicOpen g)))
          (W.basicOpen g) (by rw [AlgebraicGeometry.Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.diagonal_snd, pullback.diagonal_fst]; simp)
          ((pullback.diagonal σ).ker.sheaf.presheaf.map (homOfLE hle).op
            ((pullback.diagonal σ).ker.sectionMk _ hmem))))] at h2
    exact (add_left_cancel h2).symm
  have hkunit : IsUnit (W.presheaf.map (homOfLE (le_top : W.basicOpen g ≤ ⊤)).op (g ^ k)) := by
    have himg : (W.basicOpen g).ι ''ᵁ ⊤ = W.basicOpen g := by
      ext x
      simp
    have h1 := Stacks.AlgebraicGeometry.AffineLineInvolution.isUnit_basicOpen_appTop W g
    have h2 := h1.pow k
    rw [← himg]
    simp only [← AlgebraicGeometry.Scheme.Opens.ι_appTop, map_pow]
    exact h2
  obtain ⟨u, hu⟩ := hkunit
  have h3 := congrArg (fun t => (u.inv : Γ(W, W.basicOpen g)) • t) hkey
  simpa [smul_smul, ← hu] using h3

set_option backward.isDefEq.respectTransparency false in
/-- Section formula for the diagonal conormal square map on a pulled-back diagonal section. -/
theorem affineDiagonalSquareMap_app_pullbackSections
    {R : CommRingCat.{u}} {W W' Z : Scheme.{u}} [IsAffine W] [IsAffine W'] (σ : W ⟶ Spec R) (f₀ f₁ : W' ⟶ W)
    (j : Z ⟶ W') [IsClosedImmersion j] (hs : f₀ ≫ σ = f₁ ≫ σ)
    (sqdiag : j ≫ pullback.lift f₀ f₁ hs = (j ≫ f₀) ≫ pullback.diagonal σ)
    (Φ : (PB (pullback.lift f₀ f₁ hs)).obj (pullback.diagonal σ).ker.sheaf ⟶ j.ker.sheaf)
    (hspec : conormalSquareMap sqdiag =
      (PB (j ≫ f₀)).map (pullback.diagonal σ).conormalObjIsoPullbackKer.hom ≫
        (Scheme.Modules.pullbackComp (j ≫ f₀) (pullback.diagonal σ)).hom.app
          (pullback.diagonal σ).ker.sheaf ≫
        (Scheme.Modules.pullbackCongr sqdiag.symm).hom.app (pullback.diagonal σ).ker.sheaf ≫
        (Scheme.Modules.pullbackComp j (pullback.lift f₀ f₁ hs)).inv.app
          (pullback.diagonal σ).ker.sheaf ≫
        (PB j).map Φ ≫ j.conormalObjIsoPullbackKer.inv)
    (V : W.Opens)
    (z : Γ((pullback.diagonal σ).ker.sheaf,
      (pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)))
    (O : Z.Opens)
    (hOdiag : O ≤ (j ≫ f₀) ⁻¹ᵁ
      ((pullback.diagonal σ) ⁻¹ᵁ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V))))
    (hO' : O ≤ j ⁻¹ᵁ (pullback.lift f₀ f₁ hs ⁻¹ᵁ
      ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)))) :
    (conormalSquareMap sqdiag).app O
      ((j ≫ f₀).pullbackSectionsLE (pullback.diagonal σ).conormal.obj
        ((pullback.diagonal σ) ⁻¹ᵁ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V))) O hOdiag
        (Scheme.Modules.Hom.app (pullback.diagonal σ).conormalObjIsoPullbackKer.inv _
          ((pullback.diagonal σ).pullbackSections (pullback.diagonal σ).ker.sheaf
            ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) z))) =
    Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv O
      (j.pullbackSectionsLE j.ker.sheaf _ O hO'
        (Scheme.Modules.Hom.app Φ _
          ((pullback.lift f₀ f₁ hs).pullbackSectionsLE (pullback.diagonal σ).ker.sheaf
            _ _ le_rfl z))) := by
  rw [hspec]
  simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.ConcreteCategory.comp_apply]
  have hcancel : ∀ (U : W.Opens)
      (y : Γ(((PB (pullback.diagonal σ)).obj (pullback.diagonal σ).ker.sheaf), U)),
      Scheme.Modules.Hom.app (pullback.diagonal σ).conormalObjIsoPullbackKer.hom U
        (Scheme.Modules.Hom.app (pullback.diagonal σ).conormalObjIsoPullbackKer.inv U y) = y := by
    intro U y
    exact congrArg (fun φ => Scheme.Modules.Hom.app φ U y)
      (Iso.inv_hom_id (self := (pullback.diagonal σ).conormalObjIsoPullbackKer))
  have step1 : Scheme.Modules.Hom.app
        ((PB (j ≫ f₀)).map (pullback.diagonal σ).conormalObjIsoPullbackKer.hom) O
        ((j ≫ f₀).pullbackSectionsLE (pullback.diagonal σ).conormal.obj
          ((pullback.diagonal σ) ⁻¹ᵁ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V))) O hOdiag
          (Scheme.Modules.Hom.app (pullback.diagonal σ).conormalObjIsoPullbackKer.inv _
            ((pullback.diagonal σ).pullbackSections (pullback.diagonal σ).ker.sheaf
              ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) z))) =
      (j ≫ f₀).pullbackSectionsLE
        ((PB (pullback.diagonal σ)).obj (pullback.diagonal σ).ker.sheaf)
        ((pullback.diagonal σ) ⁻¹ᵁ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V))) O hOdiag
        ((pullback.diagonal σ).pullbackSections (pullback.diagonal σ).ker.sheaf
          ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) z) := by
    rw [Scheme.Hom.pullbackSectionsLE_naturality, hcancel]
  rw [step1]
  have inner_eq : (pullback.diagonal σ).pullbackSections (pullback.diagonal σ).ker.sheaf
        ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) z =
      (pullback.diagonal σ).pullbackSectionsLE (pullback.diagonal σ).ker.sheaf
        ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V))
        ((pullback.diagonal σ) ⁻¹ᵁ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V))) le_rfl z := by
    rw [Scheme.Hom.pullbackSectionsLE_self]
  rw [inner_eq]
  erw [Scheme.Hom.pullbackSectionsLE_comp_hom (pullback.diagonal σ)
    (pullback.diagonal σ).ker.sheaf ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V))
    (j ≫ f₀) ((pullback.diagonal σ) ⁻¹ᵁ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)))
    le_rfl hOdiag z]
  rw [Scheme.Hom.pullbackSectionsLE_congr ((j ≫ f₀) ≫ pullback.diagonal σ)
    (pullback.diagonal σ).ker.sheaf
    ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) O
    (by simpa only [Scheme.Hom.comp_preimage] using hOdiag) sqdiag.symm z]
  rw [Scheme.Hom.pullbackSectionsLE_comp (pullback.lift f₀ f₁ hs)
    (pullback.diagonal σ).ker.sheaf
    ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) j
    (pullback.lift f₀ f₁ hs ⁻¹ᵁ
      ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V))) le_rfl hO' z]
  have stepF : Scheme.Modules.Hom.app ((PB j).map Φ) O
        (j.pullbackSectionsLE ((PB (pullback.lift f₀ f₁ hs)).obj (pullback.diagonal σ).ker.sheaf)
          (pullback.lift f₀ f₁ hs ⁻¹ᵁ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V))) O hO'
          ((pullback.lift f₀ f₁ hs).pullbackSectionsLE (pullback.diagonal σ).ker.sheaf
            ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V))
            (pullback.lift f₀ f₁ hs ⁻¹ᵁ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)))
            le_rfl z)) =
      j.pullbackSectionsLE j.ker.sheaf
        (pullback.lift f₀ f₁ hs ⁻¹ᵁ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V))) O hO'
        (Scheme.Modules.Hom.app Φ _
          ((pullback.lift f₀ f₁ hs).pullbackSectionsLE (pullback.diagonal σ).ker.sheaf
            ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V))
            (pullback.lift f₀ f₁ hs ⁻¹ᵁ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)))
            le_rfl z)) :=
    Scheme.Hom.pullbackSectionsLE_naturality j _ _ _ hO' _ _
  erw [stepF]

set_option backward.isDefEq.respectTransparency false in
/-- Local section formula for the affine relative diagonal difference. -/
theorem affineRelativeDiagonalDifference_app_pullbackSections_local
    {R : CommRingCat.{u}} {W W' Z : Scheme.{u}} [IsAffine W] [IsAffine W']
    (σ : W ⟶ Spec R) (f₀ f₁ : W' ⟶ W) (j : Z ⟶ W') [IsClosedImmersion j]
    (hs : f₀ ≫ σ = f₁ ≫ σ) (hf : j ≫ f₀ = j ≫ f₁)
    [hW : W.Over (Spec R)]
    (eDiag : W.relativeDifferentials R ≅ (pullback.diagonal σ).conormal.obj)
    (heDiag : ∀ (a : Γ(W, ⊤)) (z : Γ((pullback.diagonal σ).ker.sheaf, ⊤)),
      (pullback.diagonal σ).ker.sheafι.app ⊤ z =
          (pullback.snd σ σ).appTop a - (pullback.fst σ σ).appTop a →
      eDiag.hom.app ⊤ ((W.universalDerivation R).d a) =
        Scheme.Modules.Hom.app (pullback.diagonal σ).conormalObjIsoPullbackKer.inv ⊤
          ((pullback.diagonal σ).pullbackSectionsLE (pullback.diagonal σ).ker.sheaf
            ⊤ ⊤ (by simp) z))
    (Δlocal : (PB j).obj ((PB f₀).obj (W.relativeDifferentials R)) ⟶ j.conormal.obj)
    (sqdiag : j ≫ pullback.lift f₀ f₁ hs = (j ≫ f₀) ≫ pullback.diagonal σ)
    (hform : Δlocal =
      (PB j).map ((PB f₀).map eDiag.hom) ≫
        (Scheme.Modules.pullbackComp j f₀).hom.app (pullback.diagonal σ).conormal.obj ≫
        conormalSquareMap sqdiag)
    (V : W.Opens) (a : Γ(W, V)) (O : Z.Opens)
    (hO : O ≤ j ⁻¹ᵁ (f₀ ⁻¹ᵁ V))
    (hO' : O ≤ j ⁻¹ᵁ (pullback.lift f₀ f₁ hs ⁻¹ᵁ
      ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)))) :
    ∃ zz : Γ(j.ker.sheaf, pullback.lift f₀ f₁ hs ⁻¹ᵁ
        ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V))),
      Scheme.Modules.Hom.app j.ker.sheafι _ zz =
        f₁.appLE V (pullback.lift f₀ f₁ hs ⁻¹ᵁ
            ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)))
          (le_trans (Set.preimage_mono inf_le_left)
            (le_of_eq (show pullback.lift f₀ f₁ hs ⁻¹ᵁ (pullback.snd σ σ ⁻¹ᵁ V) =
              f₁ ⁻¹ᵁ V by
              simp only [← Scheme.Hom.comp_preimage, ← Category.assoc, pullback.lift_snd]))) a -
        f₀.appLE V (pullback.lift f₀ f₁ hs ⁻¹ᵁ
            ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)))
          (le_trans (Set.preimage_mono inf_le_right)
            (le_of_eq (show pullback.lift f₀ f₁ hs ⁻¹ᵁ (pullback.fst σ σ ⁻¹ᵁ V) =
              f₀ ⁻¹ᵁ V by
              simp only [← Scheme.Hom.comp_preimage, ← Category.assoc, pullback.lift_fst]))) a ∧
      Δlocal.app O
        (j.pullbackSectionsLE ((PB f₀).obj (W.relativeDifferentials R)) (f₀ ⁻¹ᵁ V) O hO
          (f₀.pullbackSectionsLE (W.relativeDifferentials R) V (f₀ ⁻¹ᵁ V) le_rfl
            ((W.universalDerivation R).d a))) =
        Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv O
          (j.pullbackSectionsLE j.ker.sheaf _ O hO' zz) := by
  obtain ⟨z, hzι, hzsec⟩ := affineDiagonalConormalIso_hom_app_local σ eDiag heDiag V a
  obtain ⟨Φ, hΦι, hspec⟩ := conormalSquareMap_spec sqdiag
  set zz : Γ(j.ker.sheaf, pullback.lift f₀ f₁ hs ⁻¹ᵁ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V))) :=
    Scheme.Modules.Hom.app Φ _
      ((pullback.lift f₀ f₁ hs).pullbackSectionsLE (pullback.diagonal σ).ker.sheaf ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) _ le_rfl z)
    with hzzdef
  have hzzι1 : Scheme.Modules.Hom.app j.ker.sheafι _ zz =
      (pullback.lift f₀ f₁ hs).appLE ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) _ le_rfl
        (Scheme.Modules.Hom.app (pullback.diagonal σ).ker.sheafι ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) z) := by
    rw [hzzdef]
    have h2 := congrArg
      (fun ψ => Scheme.Modules.Hom.app ψ (pullback.lift f₀ f₁ hs ⁻¹ᵁ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)))
        ((pullback.lift f₀ f₁ hs).pullbackSectionsLE (pullback.diagonal σ).ker.sheaf ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) _ le_rfl z))
      hΦι
    repeat rw [Scheme.Modules.Hom.comp_app] at h2
    repeat rw [CategoryTheory.ConcreteCategory.comp_apply] at h2
    rw [Scheme.Hom.pullbackSectionsLE_naturality] at h2
    exact h2.trans (HodgeAtoms.pullbackObjUnitIso_pullbackSectionsLE _ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) _ le_rfl _)
  have hzzι : Scheme.Modules.Hom.app j.ker.sheafι _ zz =
      f₁.appLE V (pullback.lift f₀ f₁ hs ⁻¹ᵁ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)))
        (le_trans (Set.preimage_mono inf_le_left)
          (le_of_eq (show pullback.lift f₀ f₁ hs ⁻¹ᵁ (pullback.snd σ σ ⁻¹ᵁ V) =
            f₁ ⁻¹ᵁ V by
            simp only [← Scheme.Hom.comp_preimage, ← Category.assoc, pullback.lift_snd]))) a -
      f₀.appLE V (pullback.lift f₀ f₁ hs ⁻¹ᵁ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)))
        (le_trans (Set.preimage_mono inf_le_right)
          (le_of_eq (show pullback.lift f₀ f₁ hs ⁻¹ᵁ (pullback.fst σ σ ⁻¹ᵁ V) =
            f₀ ⁻¹ᵁ V by
            simp only [← Scheme.Hom.comp_preimage, ← Category.assoc, pullback.lift_fst]))) a := by
    rw [hzzι1]
    rw [hzι]
    simp only [map_sub]
    congr 1
    · simp only [← CategoryTheory.ConcreteCategory.comp_apply]
      rw [Scheme.Hom.appLE_comp_appLE]
      congr 2
      first
        | exact pullback.lift_snd f₀ f₁ hs
        | (congr; exact pullback.lift_snd f₀ f₁ hs)
    · simp only [← CategoryTheory.ConcreteCategory.comp_apply]
      rw [Scheme.Hom.appLE_comp_appLE]
      congr 2
      first
        | exact pullback.lift_fst f₀ f₁ hs
        | (congr; exact pullback.lift_fst f₀ f₁ hs)
  refine ⟨zz, hzzι, ?_⟩
  rw [hform]
  simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.ConcreteCategory.comp_apply]
  have s1 : Scheme.Modules.Hom.app ((PB j).map ((PB f₀).map eDiag.hom)) O
        (j.pullbackSectionsLE ((PB f₀).obj (W.relativeDifferentials R)) (f₀ ⁻¹ᵁ V) O hO
          (f₀.pullbackSectionsLE (W.relativeDifferentials R) V (f₀ ⁻¹ᵁ V) le_rfl
            ((W.universalDerivation R).d a))) =
      j.pullbackSectionsLE ((PB f₀).obj (pullback.diagonal σ).conormal.obj) (f₀ ⁻¹ᵁ V) O hO
        (Scheme.Modules.Hom.app ((PB f₀).map eDiag.hom) (f₀ ⁻¹ᵁ V)
          (f₀.pullbackSectionsLE (W.relativeDifferentials R) V (f₀ ⁻¹ᵁ V) le_rfl
            ((W.universalDerivation R).d a))) :=
    Scheme.Hom.pullbackSectionsLE_naturality j _ _ _ hO _ _
  have s2 : Scheme.Modules.Hom.app ((PB f₀).map eDiag.hom) (f₀ ⁻¹ᵁ V)
        (f₀.pullbackSectionsLE (W.relativeDifferentials R) V (f₀ ⁻¹ᵁ V) le_rfl
          ((W.universalDerivation R).d a)) =
      f₀.pullbackSectionsLE (pullback.diagonal σ).conormal.obj V (f₀ ⁻¹ᵁ V) le_rfl
        (Scheme.Modules.Hom.app eDiag.hom V ((W.universalDerivation R).d a)) :=
    Scheme.Hom.pullbackSectionsLE_naturality f₀ _ _ _ le_rfl _ _
  rw [s1, s2, hzsec]
  have s3 : Scheme.Modules.Hom.app
        ((Scheme.Modules.pullbackComp j f₀).hom.app (pullback.diagonal σ).conormal.obj) O
        (j.pullbackSectionsLE ((PB f₀).obj (pullback.diagonal σ).conormal.obj) (f₀ ⁻¹ᵁ V) O hO
          (f₀.pullbackSectionsLE (pullback.diagonal σ).conormal.obj V (f₀ ⁻¹ᵁ V) le_rfl
            (Scheme.Modules.Hom.app (pullback.diagonal σ).conormalObjIsoPullbackKer.inv V
              ((pullback.diagonal σ).pullbackSectionsLE (pullback.diagonal σ).ker.sheaf ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) V (by rw [AlgebraicGeometry.Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.diagonal_snd, pullback.diagonal_fst]; simp)
                z)))) =
      (j ≫ f₀).pullbackSectionsLE (pullback.diagonal σ).conormal.obj V O
        (by simpa [Scheme.Hom.comp_preimage] using hO)
        (Scheme.Modules.Hom.app (pullback.diagonal σ).conormalObjIsoPullbackKer.inv V
          ((pullback.diagonal σ).pullbackSectionsLE (pullback.diagonal σ).ker.sheaf ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) V (by rw [AlgebraicGeometry.Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, pullback.diagonal_snd, pullback.diagonal_fst]; simp) z)) :=
    Scheme.Hom.pullbackSectionsLE_comp_hom f₀ _ V j _ le_rfl hO _
  erw [s3]
  have eV : V = (pullback.diagonal σ) ⁻¹ᵁ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) := by
    rw [AlgebraicGeometry.Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage,
      ← Scheme.Hom.comp_preimage, pullback.diagonal_snd, pullback.diagonal_fst]
    simp only [Scheme.Hom.id_preimage, inf_idem]
  have hsec1 : ∀ (hV : V ≤ (pullback.diagonal σ) ⁻¹ᵁ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V))),
      (pullback.diagonal σ).pullbackSectionsLE (pullback.diagonal σ).ker.sheaf ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) V hV z =
        ((PB (pullback.diagonal σ)).obj (pullback.diagonal σ).ker.sheaf).presheaf.map
          (homOfLE (le_of_eq eV)).op
          ((pullback.diagonal σ).pullbackSections (pullback.diagonal σ).ker.sheaf ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) z) := by
    intro hV
    rw [← Scheme.Hom.pullbackSectionsLE_self]
    exact (Scheme.Hom.presheaf_map_pullbackSectionsLE _ _ _ _ le_rfl
      (homOfLE (le_of_eq eV)) z).symm
  have hsec2 : Scheme.Modules.Hom.app (pullback.diagonal σ).conormalObjIsoPullbackKer.inv V
        (((PB (pullback.diagonal σ)).obj (pullback.diagonal σ).ker.sheaf).presheaf.map
          (homOfLE (le_of_eq eV)).op
          ((pullback.diagonal σ).pullbackSections (pullback.diagonal σ).ker.sheaf ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) z)) =
      (pullback.diagonal σ).conormal.obj.val.map (homOfLE (le_of_eq eV)).op
        (Scheme.Modules.Hom.app (pullback.diagonal σ).conormalObjIsoPullbackKer.inv _
          ((pullback.diagonal σ).pullbackSections (pullback.diagonal σ).ker.sheaf ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) z)) :=
    PresheafOfModules.naturality_apply
      (pullback.diagonal σ).conormalObjIsoPullbackKer.inv.val (homOfLE (le_of_eq eV)).op _
  have hOdiag : O ≤ (j ≫ f₀) ⁻¹ᵁ ((pullback.diagonal σ) ⁻¹ᵁ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V))) := by
    have e2 : (j ≫ f₀) ⁻¹ᵁ ((pullback.diagonal σ) ⁻¹ᵁ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V))) = j ⁻¹ᵁ (f₀ ⁻¹ᵁ V) := by
      simp only [← Scheme.Hom.comp_preimage, ← eV]
    rw [e2]
    exact hO
  rw [hsec1, hsec2]
  have smap : (j ≫ f₀).pullbackSectionsLE (pullback.diagonal σ).conormal.obj V O
        (by simpa [Scheme.Hom.comp_preimage] using hO)
        ((pullback.diagonal σ).conormal.obj.val.map (homOfLE (le_of_eq eV)).op
          (Scheme.Modules.Hom.app (pullback.diagonal σ).conormalObjIsoPullbackKer.inv _
            ((pullback.diagonal σ).pullbackSections (pullback.diagonal σ).ker.sheaf ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) z))) =
      (j ≫ f₀).pullbackSectionsLE (pullback.diagonal σ).conormal.obj
        ((pullback.diagonal σ) ⁻¹ᵁ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V))) O hOdiag
        (Scheme.Modules.Hom.app (pullback.diagonal σ).conormalObjIsoPullbackKer.inv _
          ((pullback.diagonal σ).pullbackSections (pullback.diagonal σ).ker.sheaf ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) z)) :=
    Scheme.Hom.pullbackSectionsLE_map (j ≫ f₀) _ ((pullback.diagonal σ) ⁻¹ᵁ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V))) O hOdiag
      (homOfLE (le_of_eq eV)) _
      (Scheme.Modules.Hom.app (pullback.diagonal σ).conormalObjIsoPullbackKer.inv _
        ((pullback.diagonal σ).pullbackSections (pullback.diagonal σ).ker.sheaf ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) z))
  erw [smap]
  have hg : (j.ker.sheafι.val.app (Opposite.op (pullback.lift f₀ f₁ hs ⁻¹ᵁ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V))))).hom zz =
      ((pullback.lift f₀ f₁ hs).appLE ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)) (pullback.lift f₀ f₁ hs ⁻¹ᵁ ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V))) le_rfl).hom
        (((pullback.diagonal σ).ker.sheafι.val.app (Opposite.op ((pullback.snd σ σ ⁻¹ᵁ V) ⊓ (pullback.fst σ σ ⁻¹ᵁ V)))).hom z) :=
    hzzι1
  exact affineDiagonalSquareMap_app_pullbackSections σ f₀ f₁ j hs sqdiag Φ hspec V z O hOdiag hO'

end HodgeAtoms.Stack
