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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.affine_diagonal_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.geometric_chain_left_chart_section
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
/-- Section formula for a conormal square map followed by a Cartesian comparison. -/
theorem conormalSquareMap_comp_cartesianMap_app_pullbackSections
    {U U' P P' Z W' : Scheme.{u}} {ii : U ⟶ P} {ii' : U' ⟶ P'}
    [IsClosedImmersion ii] [IsClosedImmersion ii']
    {hh : U' ⟶ U} {q : P' ⟶ P} {r' : W' ⟶ P'} {j : Z ⟶ W'} {g : Z ⟶ U'}
    [IsClosedImmersion j]
    (sq : ii' ≫ q = hh ≫ ii) (cart : IsPullback j g r' ii')
    (V : P.Opens) (φ : Γ(ii.ker.sheaf, V)) (O : Z.Opens)
    (hO : O ≤ (g ≫ hh) ⁻¹ᵁ (ii ⁻¹ᵁ V))
    (hO' : O ≤ j ⁻¹ᵁ ((r' ≫ q) ⁻¹ᵁ V)) :
    ∃ w : Γ(j.ker.sheaf, (r' ≫ q) ⁻¹ᵁ V),
      Scheme.Modules.Hom.app j.ker.sheafι ((r' ≫ q) ⁻¹ᵁ V) w =
        (r' ≫ q).appLE V ((r' ≫ q) ⁻¹ᵁ V) le_rfl
          (Scheme.Modules.Hom.app ii.ker.sheafι V φ) ∧
      (((PB g).map (conormalSquareMap sq)) ≫ conormalCartesianMap cart).app O
        (g.pullbackSectionsLE ((PB hh).obj ii.conormal.obj) (hh ⁻¹ᵁ (ii ⁻¹ᵁ V)) O
          (by simpa [AlgebraicGeometry.Scheme.Hom.comp_preimage] using hO)
          (hh.pullbackSectionsLE ii.conormal.obj (ii ⁻¹ᵁ V) (hh ⁻¹ᵁ (ii ⁻¹ᵁ V)) le_rfl
            (Scheme.Modules.Hom.app ii.conormalObjIsoPullbackKer.inv _
              (ii.pullbackSections ii.ker.sheaf V φ)))) =
        Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv O
          (j.pullbackSectionsLE j.ker.sheaf ((r' ≫ q) ⁻¹ᵁ V) O hO' w) := by
  obtain ⟨Φ, hΦι, -⟩ := conormalSquareMap_spec sq
  have hφ'ι : Scheme.Modules.Hom.app ii'.ker.sheafι (q ⁻¹ᵁ V)
      (Scheme.Modules.Hom.app Φ (q ⁻¹ᵁ V)
        (q.pullbackSectionsLE ii.ker.sheaf V (q ⁻¹ᵁ V) le_rfl φ)) =
    q.appLE V (q ⁻¹ᵁ V) le_rfl (Scheme.Modules.Hom.app ii.ker.sheafι V φ) := by
    have h2 := congrArg
      (fun ψ => Scheme.Modules.Hom.app ψ (q ⁻¹ᵁ V)
        (q.pullbackSectionsLE ii.ker.sheaf V (q ⁻¹ᵁ V) le_rfl φ)) hΦι
    repeat rw [Scheme.Modules.Hom.comp_app] at h2
    repeat rw [CategoryTheory.ConcreteCategory.comp_apply] at h2
    rw [Scheme.Hom.pullbackSectionsLE_naturality] at h2
    exact h2.trans (HodgeAtoms.pullbackObjUnitIso_pullbackSectionsLE q V (q ⁻¹ᵁ V)
      le_rfl _)
  obtain ⟨w, hwι, hwsec⟩ := conormalCartesianMap_app_pullbackSectionsLE_cart cart
    (q ⁻¹ᵁ V)
    (Scheme.Modules.Hom.app Φ (q ⁻¹ᵁ V)
      (q.pullbackSectionsLE ii.ker.sheaf V (q ⁻¹ᵁ V) le_rfl φ))
  refine ⟨w, ?_, ?_⟩
  · calc Scheme.Modules.Hom.app j.ker.sheafι ((r' ≫ q) ⁻¹ᵁ V) w =
        r'.appLE (q ⁻¹ᵁ V) (r' ⁻¹ᵁ (q ⁻¹ᵁ V)) le_rfl
          (Scheme.Modules.Hom.app ii'.ker.sheafι (q ⁻¹ᵁ V)
            (Scheme.Modules.Hom.app Φ (q ⁻¹ᵁ V)
              (q.pullbackSectionsLE ii.ker.sheaf V (q ⁻¹ᵁ V) le_rfl φ))) := hwι
      _ = r'.appLE (q ⁻¹ᵁ V) (r' ⁻¹ᵁ (q ⁻¹ᵁ V)) le_rfl
            (q.appLE V (q ⁻¹ᵁ V) le_rfl
              (Scheme.Modules.Hom.app ii.ker.sheafι V φ)) := by rw [hφ'ι]
      _ = (r' ≫ q).appLE V ((r' ≫ q) ⁻¹ᵁ V) le_rfl
            (Scheme.Modules.Hom.app ii.ker.sheafι V φ) := by
        simp only [← CategoryTheory.ConcreteCategory.comp_apply]
        exact congrArg
          (fun ψ : Γ(P, V) ⟶ Γ(W', r' ⁻¹ᵁ (q ⁻¹ᵁ V)) =>
            ConcreteCategory.hom ψ (Scheme.Modules.Hom.app ii.ker.sheafι V φ))
          (Scheme.Hom.appLE_comp_appLE r' q V (q ⁻¹ᵁ V) (r' ⁻¹ᵁ (q ⁻¹ᵁ V)) le_rfl le_rfl)
  · rw [Scheme.Modules.Hom.comp_app, CategoryTheory.ConcreteCategory.comp_apply,
      Scheme.Hom.pullbackSectionsLE_naturality]
    have hUV : (ii' ⁻¹ᵁ (q ⁻¹ᵁ V)) = hh ⁻¹ᵁ (ii ⁻¹ᵁ V) := by
      simp only [← Scheme.Hom.comp_preimage, sq]
    have hc := conormalSquareMap_app_pullbackSectionsLE sq V (q ⁻¹ᵁ V) le_rfl φ
      (Scheme.Modules.Hom.app Φ (q ⁻¹ᵁ V)
        (q.pullbackSectionsLE ii.ker.sheaf V (q ⁻¹ᵁ V) le_rfl φ)) hφ'ι
      (hh ⁻¹ᵁ (ii ⁻¹ᵁ V)) le_rfl (le_of_eq hUV.symm)
    rw [hc]
    have hs1 : Scheme.Modules.Hom.app ii'.conormalObjIsoPullbackKer.inv
          (hh ⁻¹ᵁ (ii ⁻¹ᵁ V))
          (ii'.pullbackSectionsLE ii'.ker.sheaf (q ⁻¹ᵁ V) (hh ⁻¹ᵁ (ii ⁻¹ᵁ V))
            (le_of_eq hUV.symm)
            (Scheme.Modules.Hom.app Φ (q ⁻¹ᵁ V)
              (q.pullbackSectionsLE ii.ker.sheaf V (q ⁻¹ᵁ V) le_rfl φ))) =
        ii'.conormal.obj.val.map (homOfLE (le_of_eq hUV.symm)).op
          (Scheme.Modules.Hom.app ii'.conormalObjIsoPullbackKer.inv (ii' ⁻¹ᵁ (q ⁻¹ᵁ V))
            (ii'.pullbackSectionsLE ii'.ker.sheaf (q ⁻¹ᵁ V) (ii' ⁻¹ᵁ (q ⁻¹ᵁ V)) le_rfl
              (Scheme.Modules.Hom.app Φ (q ⁻¹ᵁ V)
                (q.pullbackSectionsLE ii.ker.sheaf V (q ⁻¹ᵁ V) le_rfl φ)))) := by
      rw [show ii'.pullbackSectionsLE ii'.ker.sheaf (q ⁻¹ᵁ V) (hh ⁻¹ᵁ (ii ⁻¹ᵁ V))
            (le_of_eq hUV.symm)
            (Scheme.Modules.Hom.app Φ (q ⁻¹ᵁ V)
              (q.pullbackSectionsLE ii.ker.sheaf V (q ⁻¹ᵁ V) le_rfl φ)) =
          ((PB ii').obj ii'.ker.sheaf).presheaf.map (homOfLE (le_of_eq hUV.symm)).op
            (ii'.pullbackSectionsLE ii'.ker.sheaf (q ⁻¹ᵁ V) (ii' ⁻¹ᵁ (q ⁻¹ᵁ V)) le_rfl
              (Scheme.Modules.Hom.app Φ (q ⁻¹ᵁ V)
                (q.pullbackSectionsLE ii.ker.sheaf V (q ⁻¹ᵁ V) le_rfl φ))) from
        (Scheme.Hom.presheaf_map_pullbackSectionsLE ii' ii'.ker.sheaf (q ⁻¹ᵁ V)
          (ii' ⁻¹ᵁ (q ⁻¹ᵁ V)) le_rfl (homOfLE (le_of_eq hUV.symm)) _).symm]
      exact PresheafOfModules.naturality_apply ii'.conormalObjIsoPullbackKer.inv.val (homOfLE (le_of_eq hUV.symm)).op _
    have hs2 : g.pullbackSectionsLE ii'.conormal.obj (hh ⁻¹ᵁ (ii ⁻¹ᵁ V)) O
          (by simpa [AlgebraicGeometry.Scheme.Hom.comp_preimage] using hO)
          (Scheme.Modules.Hom.app ii'.conormalObjIsoPullbackKer.inv (hh ⁻¹ᵁ (ii ⁻¹ᵁ V))
            (ii'.pullbackSectionsLE ii'.ker.sheaf (q ⁻¹ᵁ V) (hh ⁻¹ᵁ (ii ⁻¹ᵁ V))
              (le_of_eq hUV.symm)
              (Scheme.Modules.Hom.app Φ (q ⁻¹ᵁ V)
                (q.pullbackSectionsLE ii.ker.sheaf V (q ⁻¹ᵁ V) le_rfl φ)))) =
        g.pullbackSectionsLE ii'.conormal.obj (ii' ⁻¹ᵁ (q ⁻¹ᵁ V)) O
          (by simpa [Scheme.Hom.comp_preimage, hUV] using hO)
          (Scheme.Modules.Hom.app ii'.conormalObjIsoPullbackKer.inv (ii' ⁻¹ᵁ (q ⁻¹ᵁ V))
            (ii'.pullbackSectionsLE ii'.ker.sheaf (q ⁻¹ᵁ V) (ii' ⁻¹ᵁ (q ⁻¹ᵁ V)) le_rfl
              (Scheme.Modules.Hom.app Φ (q ⁻¹ᵁ V)
                (q.pullbackSectionsLE ii.ker.sheaf V (q ⁻¹ᵁ V) le_rfl φ)))) := by
      rw [hs1]
      exact Scheme.Hom.pullbackSectionsLE_map g ii'.conormal.obj (ii' ⁻¹ᵁ (q ⁻¹ᵁ V)) O
        (by simpa [Scheme.Hom.comp_preimage, hUV] using hO)
        (homOfLE (le_of_eq hUV.symm)) _ _
    rw [hs2]
    exact hwsec O (by simpa [Scheme.Hom.comp_preimage, hUV] using hO) hO'

set_option backward.isDefEq.respectTransparency false in
/-- Two maps out of a twice-pulled-back conormal module agree if they agree on pullbacks of
classes of ideal sections. -/
theorem pullback_conormal_hom_ext_pullbackSections
    {Z U' U P : Scheme.{u}} {g : Z ⟶ U'} {hh : U' ⟶ U} {ii : U ⟶ P}
    [IsClosedImmersion ii] {N : Z.Modules}
    (Φ Ψ : (PB g).obj ((PB hh).obj ii.conormal.obj) ⟶ N)
    (hgen : ∀ (V : P.Opens) (φ : Γ(ii.ker.sheaf, V)) (O : Z.Opens)
      (hO : O ≤ (g ≫ hh) ⁻¹ᵁ (ii ⁻¹ᵁ V)),
      Φ.app O
        (g.pullbackSectionsLE ((PB hh).obj ii.conormal.obj) (hh ⁻¹ᵁ (ii ⁻¹ᵁ V)) O
          (by simpa [AlgebraicGeometry.Scheme.Hom.comp_preimage] using hO)
          (hh.pullbackSectionsLE ii.conormal.obj (ii ⁻¹ᵁ V) (hh ⁻¹ᵁ (ii ⁻¹ᵁ V)) le_rfl
            (Scheme.Modules.Hom.app ii.conormalObjIsoPullbackKer.inv _
              (ii.pullbackSections ii.ker.sheaf V φ)))) =
      Ψ.app O
        (g.pullbackSectionsLE ((PB hh).obj ii.conormal.obj) (hh ⁻¹ᵁ (ii ⁻¹ᵁ V)) O
          (by simpa [AlgebraicGeometry.Scheme.Hom.comp_preimage] using hO)
          (hh.pullbackSectionsLE ii.conormal.obj (ii ⁻¹ᵁ V) (hh ⁻¹ᵁ (ii ⁻¹ᵁ V)) le_rfl
            (Scheme.Modules.Hom.app ii.conormalObjIsoPullbackKer.inv _
              (ii.pullbackSections ii.ker.sheaf V φ))))) :
    Φ = Ψ := by
  apply Scheme.Modules.hom_ext
  intro O
  have hps_gen : ∀ {Y X : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules) (U : X.Opens)
      (V : Y.Opens) (hV : V ≤ f ⁻¹ᵁ U) (t : Γ(M, U)),
      Stacks.AlgebraicGeometry.pullbackSectionHom f M U V hV t =
        f.pullbackSectionsLE M U V hV t := by
    intro Y X f M U V hV t
    erw [Stacks.AlgebraicGeometry.pullbackSectionHom_apply]
    rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
    exact rfl
  ext s
  refine TopCat.Presheaf.IsSheaf.section_ext N.isSheaf (fun y hy => ?_)
  obtain ⟨W, hWO, U1, hWU1, hyW, hsW⟩ :=
    Stacks.AlgebraicGeometry.exists_span_pullbackSection g
      ((PB hh).obj ii.conormal.obj) O s y hy
  refine ⟨W, hWO, hyW, ?_⟩
  have eΦ : N.presheaf.map (homOfLE hWO).op (Φ.app O s) =
      Φ.app W (((PB g).obj ((PB hh).obj ii.conormal.obj)).presheaf.map
        (homOfLE hWO).op s) :=
    (PresheafOfModules.naturality_apply Φ.val (homOfLE hWO).op s).symm
  have eΨ : N.presheaf.map (homOfLE hWO).op (Ψ.app O s) =
      Ψ.app W (((PB g).obj ((PB hh).obj ii.conormal.obj)).presheaf.map
        (homOfLE hWO).op s) :=
    (PresheafOfModules.naturality_apply Ψ.val (homOfLE hWO).op s).symm
  rw [eΦ, eΨ]
  refine Submodule.span_induction (p := fun σ _ => Φ.app W σ = Ψ.app W σ) ?_ ?_ ?_ ?_ hsW
  · intro t ht
    obtain ⟨t, rfl⟩ := ht
    have hps : Stacks.AlgebraicGeometry.pullbackSectionHom g
          ((PB hh).obj ii.conormal.obj) U1 W hWU1 t =
        g.pullbackSectionsLE ((PB hh).obj ii.conormal.obj) U1 W hWU1 t :=
        hps_gen g ((PB hh).obj ii.conormal.obj) U1 W hWU1 t
    dsimp only
    rw [hps]
    refine TopCat.Presheaf.IsSheaf.section_ext N.isSheaf (fun y2 hy2 => ?_)
    obtain ⟨W1, hW1U1, U2, hW1U2, hy2W1, htW1⟩ :=
      Stacks.AlgebraicGeometry.exists_span_pullbackSection hh ii.conormal.obj U1 t
        (g y2) (hWU1 hy2)
    refine ⟨W ⊓ g ⁻¹ᵁ W1, inf_le_left, ⟨hy2, hy2W1⟩, ?_⟩
    have eΦ2 : N.presheaf.map (homOfLE inf_le_left).op
          (Φ.app W (g.pullbackSectionsLE ((PB hh).obj ii.conormal.obj) U1 W hWU1 t)) =
        Φ.app (W ⊓ g ⁻¹ᵁ W1)
          (((PB g).obj ((PB hh).obj ii.conormal.obj)).presheaf.map
            (homOfLE inf_le_left).op
            (g.pullbackSectionsLE ((PB hh).obj ii.conormal.obj) U1 W hWU1 t)) :=
      (PresheafOfModules.naturality_apply Φ.val (homOfLE inf_le_left).op _).symm
    have eΨ2 : N.presheaf.map (homOfLE inf_le_left).op
          (Ψ.app W (g.pullbackSectionsLE ((PB hh).obj ii.conormal.obj) U1 W hWU1 t)) =
        Ψ.app (W ⊓ g ⁻¹ᵁ W1)
          (((PB g).obj ((PB hh).obj ii.conormal.obj)).presheaf.map
            (homOfLE inf_le_left).op
            (g.pullbackSectionsLE ((PB hh).obj ii.conormal.obj) U1 W hWU1 t)) :=
      (PresheafOfModules.naturality_apply Ψ.val (homOfLE inf_le_left).op _).symm
    rw [eΦ2, eΨ2, Scheme.Hom.presheaf_map_pullbackSectionsLE]
    erw [← Scheme.Hom.pullbackSectionsLE_map g ((PB hh).obj ii.conormal.obj) U1
      (W ⊓ g ⁻¹ᵁ W1) (inf_le_left.trans hWU1) (homOfLE hW1U1) inf_le_right t]
    refine Submodule.span_induction
      (p := fun σ _ => Φ.app (W ⊓ g ⁻¹ᵁ W1)
        (g.pullbackSectionsLE ((PB hh).obj ii.conormal.obj) W1 (W ⊓ g ⁻¹ᵁ W1) _ σ) =
          Ψ.app (W ⊓ g ⁻¹ᵁ W1)
            (g.pullbackSectionsLE ((PB hh).obj ii.conormal.obj) W1 (W ⊓ g ⁻¹ᵁ W1) _ σ))
      ?_ ?_ ?_ ?_ htW1
    · intro c' hc'
      obtain ⟨c', rfl⟩ := hc'
      have hps2 : Stacks.AlgebraicGeometry.pullbackSectionHom hh ii.conormal.obj
            U2 W1 hW1U2 c' =
          hh.pullbackSectionsLE ii.conormal.obj U2 W1 hW1U2 c' :=
            hps_gen hh ii.conormal.obj U2 W1 hW1U2 c'
      dsimp only
      rw [hps2]
      refine TopCat.Presheaf.IsSheaf.section_ext N.isSheaf (fun y3 hy3 => ?_)
      obtain ⟨W2, hW2U2, V, hW2V, hy3W2, hc'W2⟩ :=
        Stacks.AlgebraicGeometry.exists_span_pullbackSection ii ii.ker.sheaf U2
          (Scheme.Modules.Hom.app ii.conormalObjIsoPullbackKer.hom U2 c')
          (hh (g y3)) (hW1U2 hy3.2)
      refine ⟨(W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2, inf_le_left, ⟨hy3, hy3W2⟩, ?_⟩
      have eΦ3 : N.presheaf.map (homOfLE inf_le_left).op
            (Φ.app (W ⊓ g ⁻¹ᵁ W1)
              (g.pullbackSectionsLE ((PB hh).obj ii.conormal.obj) W1
                (W ⊓ g ⁻¹ᵁ W1) inf_le_right (hh.pullbackSectionsLE ii.conormal.obj U2 W1
                  hW1U2 c'))) =
          Φ.app ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2)
            (((PB g).obj ((PB hh).obj ii.conormal.obj)).presheaf.map
              (homOfLE inf_le_left).op
              (g.pullbackSectionsLE ((PB hh).obj ii.conormal.obj) W1
                (W ⊓ g ⁻¹ᵁ W1) inf_le_right (hh.pullbackSectionsLE ii.conormal.obj U2 W1
                  hW1U2 c'))) :=
        (PresheafOfModules.naturality_apply Φ.val (homOfLE inf_le_left).op
          (g.pullbackSectionsLE ((PB hh).obj ii.conormal.obj) W1
            (W ⊓ g ⁻¹ᵁ W1) inf_le_right (hh.pullbackSectionsLE ii.conormal.obj U2 W1
              hW1U2 c'))).symm
      have eΨ3 : N.presheaf.map (homOfLE inf_le_left).op
            (Ψ.app (W ⊓ g ⁻¹ᵁ W1)
              (g.pullbackSectionsLE ((PB hh).obj ii.conormal.obj) W1
                (W ⊓ g ⁻¹ᵁ W1) inf_le_right (hh.pullbackSectionsLE ii.conormal.obj U2 W1
                  hW1U2 c'))) =
          Ψ.app ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2)
            (((PB g).obj ((PB hh).obj ii.conormal.obj)).presheaf.map
              (homOfLE inf_le_left).op
              (g.pullbackSectionsLE ((PB hh).obj ii.conormal.obj) W1
                (W ⊓ g ⁻¹ᵁ W1) inf_le_right (hh.pullbackSectionsLE ii.conormal.obj U2 W1
                  hW1U2 c'))) :=
        (PresheafOfModules.naturality_apply Ψ.val (homOfLE inf_le_left).op
          (g.pullbackSectionsLE ((PB hh).obj ii.conormal.obj) W1
            (W ⊓ g ⁻¹ᵁ W1) inf_le_right (hh.pullbackSectionsLE ii.conormal.obj U2 W1
              hW1U2 c'))).symm
      erw [eΦ3, eΨ3, Scheme.Hom.presheaf_map_pullbackSectionsLE]
      have ecomp : g.pullbackSectionsLE ((PB hh).obj ii.conormal.obj) W1
            ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2) (inf_le_left.trans inf_le_right)
            (hh.pullbackSectionsLE ii.conormal.obj U2 W1 hW1U2 c') =
          Scheme.Modules.Hom.app
            ((Scheme.Modules.pullbackComp g hh).inv.app ii.conormal.obj)
            ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2)
            ((g ≫ hh).pullbackSectionsLE ii.conormal.obj U2
              ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2)
              (inf_le_right.trans (Set.preimage_mono hW2U2)) c') := by
        have hcomp := Scheme.Hom.pullbackSectionsLE_comp_hom hh ii.conormal.obj U2 g
          W1 hW1U2 (W := ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2)) (by
            have hle : ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2) ≤ g ⁻¹ᵁ W1 :=
              inf_le_left.trans inf_le_right
            simpa [Scheme.Hom.comp_preimage] using hle) c'
        calc g.pullbackSectionsLE ((PB hh).obj ii.conormal.obj) W1
                ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2) (inf_le_left.trans inf_le_right)
                (hh.pullbackSectionsLE ii.conormal.obj U2 W1 hW1U2 c') =
              Scheme.Modules.Hom.app
                ((Scheme.Modules.pullbackComp g hh).inv.app ii.conormal.obj)
                ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2)
                (Scheme.Modules.Hom.app
                  ((Scheme.Modules.pullbackComp g hh).hom.app ii.conormal.obj)
                  ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2)
                  (g.pullbackSectionsLE ((PB hh).obj ii.conormal.obj) W1
                    ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2) (inf_le_left.trans inf_le_right)
                    (hh.pullbackSectionsLE ii.conormal.obj U2 W1 hW1U2 c'))) :=
            (congrArg (fun φ => Scheme.Modules.Hom.app φ
                ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2)
                (g.pullbackSectionsLE ((PB hh).obj ii.conormal.obj) W1
                  ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2) (inf_le_left.trans inf_le_right)
                  (hh.pullbackSectionsLE ii.conormal.obj U2 W1 hW1U2 c')))
              (Iso.hom_inv_id
                (self := (Scheme.Modules.pullbackComp g hh).app ii.conormal.obj))).symm
          _ = Scheme.Modules.Hom.app
                ((Scheme.Modules.pullbackComp g hh).inv.app ii.conormal.obj)
                ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2)
                ((g ≫ hh).pullbackSectionsLE ii.conormal.obj U2
                  ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2)
                  (inf_le_right.trans (Set.preimage_mono hW2U2)) c') := by
            rw [hcomp]
      erw [ecomp]
      have eiso : (Scheme.Modules.presheaf ii.conormal.obj).map (homOfLE hW2U2).op c' =
          Scheme.Modules.Hom.app ii.conormalObjIsoPullbackKer.inv W2
            (((PB ii).obj ii.ker.sheaf).val.map (homOfLE hW2U2).op
              (Scheme.Modules.Hom.app ii.conormalObjIsoPullbackKer.hom U2 c')) := by
        have h1 : ∀ (U : U.Opens) (t : Γ(ii.conormal.obj, U)),
            Scheme.Modules.Hom.app ii.conormalObjIsoPullbackKer.inv U
              (Scheme.Modules.Hom.app ii.conormalObjIsoPullbackKer.hom U t) = t :=
          fun U t => congrArg (fun φ => Scheme.Modules.Hom.app φ U t)
            (Iso.hom_inv_id (self := ii.conormalObjIsoPullbackKer))
        calc (Scheme.Modules.presheaf ii.conormal.obj).map (homOfLE hW2U2).op c' =
              Scheme.Modules.Hom.app ii.conormalObjIsoPullbackKer.inv W2
                (Scheme.Modules.Hom.app ii.conormalObjIsoPullbackKer.hom W2
                  ((Scheme.Modules.presheaf ii.conormal.obj).map (homOfLE hW2U2).op c')) :=
            (h1 W2 _).symm
          _ = Scheme.Modules.Hom.app ii.conormalObjIsoPullbackKer.inv W2
                (((PB ii).obj ii.ker.sheaf).presheaf.map (homOfLE hW2U2).op
                  (Scheme.Modules.Hom.app ii.conormalObjIsoPullbackKer.hom U2 c')) := by
            congr 1
            exact PresheafOfModules.naturality_apply
              ii.conormalObjIsoPullbackKer.hom.val (homOfLE hW2U2).op c'
      erw [← Scheme.Hom.pullbackSectionsLE_map (g ≫ hh) ii.conormal.obj U2
        ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2) _ (homOfLE hW2U2) _ c']
      rw [eiso]
      refine Submodule.span_induction
        (p := fun σ _ => Φ.app ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2)
          (Scheme.Modules.Hom.app
            ((Scheme.Modules.pullbackComp g hh).inv.app ii.conormal.obj)
            ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2)
            ((g ≫ hh).pullbackSectionsLE ii.conormal.obj W2
              ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2) inf_le_right
              (Scheme.Modules.Hom.app ii.conormalObjIsoPullbackKer.inv W2 σ))) =
            Ψ.app ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2)
              (Scheme.Modules.Hom.app
                ((Scheme.Modules.pullbackComp g hh).inv.app ii.conormal.obj)
                ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2)
                ((g ≫ hh).pullbackSectionsLE ii.conormal.obj W2
                  ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2) inf_le_right
                  (Scheme.Modules.Hom.app ii.conormalObjIsoPullbackKer.inv W2 σ))))
        ?_ ?_ ?_ ?_ hc'W2
      · intro s' hs'
        obtain ⟨φ, rfl⟩ := hs'
        have hps3 : Stacks.AlgebraicGeometry.pullbackSectionHom ii ii.ker.sheaf
              V W2 hW2V φ =
            ii.pullbackSectionsLE ii.ker.sheaf V W2 hW2V φ :=
              hps_gen ii ii.ker.sheaf V W2 hW2V φ
        dsimp only
        rw [hps3]
        have ec : Scheme.Modules.Hom.app ii.conormalObjIsoPullbackKer.inv W2
              (ii.pullbackSectionsLE ii.ker.sheaf V W2 hW2V φ) =
            ii.conormal.obj.val.map (homOfLE hW2V).op
              (Scheme.Modules.Hom.app ii.conormalObjIsoPullbackKer.inv (ii ⁻¹ᵁ V)
                (ii.pullbackSections ii.ker.sheaf V φ)) := by
          rw [show ii.pullbackSectionsLE ii.ker.sheaf V W2 hW2V φ =
              ((PB ii).obj ii.ker.sheaf).presheaf.map (homOfLE hW2V).op
                (ii.pullbackSectionsLE ii.ker.sheaf V (ii ⁻¹ᵁ V) le_rfl φ) from
            (Scheme.Hom.presheaf_map_pullbackSectionsLE ii ii.ker.sheaf V
              (ii ⁻¹ᵁ V) le_rfl (homOfLE hW2V) φ).symm,
            Scheme.Hom.pullbackSectionsLE_self]
          exact PresheafOfModules.naturality_apply
            ii.conormalObjIsoPullbackKer.inv.val (homOfLE hW2V).op _
        rw [ec]
        have hle2 : ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2) ≤ (g ≫ hh) ⁻¹ᵁ (ii ⁻¹ᵁ V) := by
          intro x hx
          exact hW2V hx.2
        have hle3 : ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2) ≤ g ⁻¹ᵁ (hh ⁻¹ᵁ (ii ⁻¹ᵁ V)) := by
          intro x hx
          exact hW2V hx.2
        erw [Scheme.Hom.pullbackSectionsLE_map (g ≫ hh) ii.conormal.obj (ii ⁻¹ᵁ V)
          ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2) hle2
          (homOfLE hW2V) _ _]
        have ecomp2 : (g ≫ hh).pullbackSectionsLE ii.conormal.obj (ii ⁻¹ᵁ V)
              ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2) hle2
              (Scheme.Modules.Hom.app ii.conormalObjIsoPullbackKer.inv (ii ⁻¹ᵁ V)
                (ii.pullbackSections ii.ker.sheaf V φ)) =
            Scheme.Modules.Hom.app
              ((Scheme.Modules.pullbackComp g hh).hom.app ii.conormal.obj)
              ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2)
              (g.pullbackSectionsLE ((PB hh).obj ii.conormal.obj)
                (hh ⁻¹ᵁ (ii ⁻¹ᵁ V)) ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2) hle3
                (hh.pullbackSectionsLE ii.conormal.obj (ii ⁻¹ᵁ V)
                  (hh ⁻¹ᵁ (ii ⁻¹ᵁ V)) le_rfl
                  (Scheme.Modules.Hom.app ii.conormalObjIsoPullbackKer.inv _
                    (ii.pullbackSections ii.ker.sheaf V φ)))) :=
          (Scheme.Hom.pullbackSectionsLE_comp_hom hh ii.conormal.obj (ii ⁻¹ᵁ V) g
            (hh ⁻¹ᵁ (ii ⁻¹ᵁ V)) le_rfl _ _).symm
        rw [ecomp2]
        have hcancel2 : ∀ (U : Z.Opens)
            (t : Γ(((PB g).obj ((PB hh).obj ii.conormal.obj)), U)),
            Scheme.Modules.Hom.app
                ((Scheme.Modules.pullbackComp g hh).inv.app ii.conormal.obj) U
                (Scheme.Modules.Hom.app
                  ((Scheme.Modules.pullbackComp g hh).hom.app ii.conormal.obj) U t) =
              t :=
          fun U t => congrArg (fun φ => Scheme.Modules.Hom.app φ U t)
            (Iso.hom_inv_id
              (self := (Scheme.Modules.pullbackComp g hh).app ii.conormal.obj))
        rw [hcancel2]
        have hle : ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2) ≤ (g ≫ hh) ⁻¹ᵁ (ii ⁻¹ᵁ V) := by
          intro x hx
          exact hW2V hx.2
        exact hgen V φ _ hle
      · simp only [map_zero]
      · intro x' y' _ _ hx hy
        simp only [map_add]
        exact congrArg₂ _ hx hy
      · intro r x' _ hx
        have e1 : Scheme.Modules.Hom.app ii.conormalObjIsoPullbackKer.inv W2 (r • x') =
            r • Scheme.Modules.Hom.app ii.conormalObjIsoPullbackKer.inv W2 x' :=
          by simp only [Scheme.Modules.Hom.app_smul]
        have e2 : (g ≫ hh).pullbackSectionsLE ii.conormal.obj W2
              ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2) inf_le_right
              (r • Scheme.Modules.Hom.app ii.conormalObjIsoPullbackKer.inv W2 x') =
            ((g ≫ hh).appLE W2 ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2) inf_le_right).hom r •
              (g ≫ hh).pullbackSectionsLE ii.conormal.obj W2
                ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2) inf_le_right
                (Scheme.Modules.Hom.app ii.conormalObjIsoPullbackKer.inv W2 x') :=
          by simp only [map_smulₛₗ]
        have e3 : ∀ (θ : ((PB g).obj ((PB hh).obj ii.conormal.obj)) ⟶ N),
            Scheme.Modules.Hom.app θ ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2)
              (((g ≫ hh).appLE W2 ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2)
                inf_le_right).hom r •
                Scheme.Modules.Hom.app
                  ((Scheme.Modules.pullbackComp g hh).inv.app ii.conormal.obj)
                  ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2)
                  ((g ≫ hh).pullbackSectionsLE ii.conormal.obj W2
                    ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2) inf_le_right
                    (Scheme.Modules.Hom.app ii.conormalObjIsoPullbackKer.inv W2 x'))) =
              ((g ≫ hh).appLE W2 ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2)
                inf_le_right).hom r •
                Scheme.Modules.Hom.app θ ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2)
                  (Scheme.Modules.Hom.app
                    ((Scheme.Modules.pullbackComp g hh).inv.app ii.conormal.obj)
                    ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2)
                    ((g ≫ hh).pullbackSectionsLE ii.conormal.obj W2
                      ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2) inf_le_right
                      (Scheme.Modules.Hom.app ii.conormalObjIsoPullbackKer.inv W2 x'))) :=
          fun θ => by simp only [Scheme.Modules.Hom.app_smul]
        have e3c : Scheme.Modules.Hom.app
              ((Scheme.Modules.pullbackComp g hh).inv.app ii.conormal.obj)
              ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2)
              (((g ≫ hh).appLE W2 ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2) inf_le_right).hom r •
                (g ≫ hh).pullbackSectionsLE ii.conormal.obj W2
                  ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2) inf_le_right
                  (Scheme.Modules.Hom.app ii.conormalObjIsoPullbackKer.inv W2 x')) =
            ((g ≫ hh).appLE W2 ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2) inf_le_right).hom r •
              Scheme.Modules.Hom.app
                ((Scheme.Modules.pullbackComp g hh).inv.app ii.conormal.obj)
                ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2)
                ((g ≫ hh).pullbackSectionsLE ii.conormal.obj W2
                  ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2) inf_le_right
                  (Scheme.Modules.Hom.app ii.conormalObjIsoPullbackKer.inv W2 x')) := by
          simp only [Scheme.Modules.Hom.app_smul]
        rw [e1, e2, e3c, e3 Φ, e3 Ψ]
        exact congrArg (fun t => ((g ≫ hh).appLE W2
          ((W ⊓ g ⁻¹ᵁ W1) ⊓ (g ≫ hh) ⁻¹ᵁ W2) inf_le_right).hom r • t) hx
    · simp only [map_zero]
    · intro x' y' _ _ hx hy
      simp only [map_add]
      exact congrArg₂ _ hx hy
    · intro r x' _ hx
      have e1 : g.pullbackSectionsLE ((PB hh).obj ii.conormal.obj) W1
            (W ⊓ g ⁻¹ᵁ W1) inf_le_right (r • x') =
          (g.appLE W1 (W ⊓ g ⁻¹ᵁ W1) inf_le_right).hom r •
            g.pullbackSectionsLE ((PB hh).obj ii.conormal.obj) W1
              (W ⊓ g ⁻¹ᵁ W1) inf_le_right x' :=
        by simp only [map_smulₛₗ]
      have e2 : ∀ (θ : ((PB g).obj ((PB hh).obj ii.conormal.obj)) ⟶ N),
          Scheme.Modules.Hom.app θ (W ⊓ g ⁻¹ᵁ W1)
            ((g.appLE W1 (W ⊓ g ⁻¹ᵁ W1) inf_le_right).hom r •
              g.pullbackSectionsLE ((PB hh).obj ii.conormal.obj) W1
                (W ⊓ g ⁻¹ᵁ W1) inf_le_right x') =
            (g.appLE W1 (W ⊓ g ⁻¹ᵁ W1) inf_le_right).hom r •
              Scheme.Modules.Hom.app θ (W ⊓ g ⁻¹ᵁ W1)
                (g.pullbackSectionsLE ((PB hh).obj ii.conormal.obj) W1
                  (W ⊓ g ⁻¹ᵁ W1) inf_le_right x') :=
        fun θ => by simp only [Scheme.Modules.Hom.app_smul]
      rw [e1, e2 Φ, e2 Ψ]
      exact congrArg (fun t => (g.appLE W1 (W ⊓ g ⁻¹ᵁ W1) inf_le_right).hom r • t) hx
  · simp only [map_zero]
  · intro x' y' _ _ hx hy
    simp only [map_add]
    exact congrArg₂ _ hx hy
  · intro r x' _ hx
    simp only [Scheme.Modules.Hom.app_smul]
    exact congrArg _ hx

set_option backward.isDefEq.respectTransparency false in
/-- Assembly step for the geometric chain: from the per-chart section identity, the
pulled-back composite of the differential with the difference and the cartesian
comparison equals the pulled difference of the two conormal square maps. -/
theorem geometricChainLeft_assembly {R : CommRingCat.{0}} {P P' U U' W W' Z : Scheme.{0}}
    {i : U ⟶ P} [IsClosedImmersion i] {i' : U' ⟶ P'} [IsClosedImmersion i'] {h : U' ⟶ U}
    {q₀ q₁ : P' ⟶ P} {Ω : P.Modules}
    {r : W ⟶ P} {r' : W' ⟶ P'} {j : Z ⟶ W'} {g : Z ⟶ U'} [IsClosedImmersion j]
    (cart : IsPullback j g r' i') {f₀ f₁ : W' ⟶ W} {σ : W ⟶ Spec R}
    (hs : f₀ ≫ σ = f₁ ≫ σ) (hf : j ≫ f₀ = j ≫ f₁)
    (comm₀ : (g ≫ h) ≫ i = (j ≫ f₀) ≫ r)
    (hliftEq₁ : f₁ ≫ r = r' ≫ q₁) (hliftEq₀ : f₀ ≫ r = r' ≫ q₀)
    (sq₁' : i' ≫ q₁ = h ≫ i) (sq₀' : i' ≫ q₀ = h ≫ i)
    (dh : (PB h).obj i.conormal.obj ⟶ (PB h).obj ((PB i).obj Ω))
    (Δ : (PB h).obj ((PB i).obj Ω) ⟶ i'.conormal.obj)
    (hδSec : ∀ (V : P.Opens) (φ : Γ(i.ker.sheaf, V)) (O : Z.Opens)
      (hO : O ≤ (g ≫ h) ⁻¹ᵁ (i ⁻¹ᵁ V))
      (hO' : O ≤ j ⁻¹ᵁ (pullback.lift f₀ f₁ hs ⁻¹ᵁ
        ((pullback.snd σ σ ⁻¹ᵁ (r ⁻¹ᵁ V)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (r ⁻¹ᵁ V))))),
      ∃ zz : Γ(j.ker.sheaf, pullback.lift f₀ f₁ hs ⁻¹ᵁ
          ((pullback.snd σ σ ⁻¹ᵁ (r ⁻¹ᵁ V)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (r ⁻¹ᵁ V)))),
        Scheme.Modules.Hom.app j.ker.sheafι _ zz =
          f₁.appLE (r ⁻¹ᵁ V) (pullback.lift f₀ f₁ hs ⁻¹ᵁ
              ((pullback.snd σ σ ⁻¹ᵁ (r ⁻¹ᵁ V)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (r ⁻¹ᵁ V))))
            (le_trans (Set.preimage_mono inf_le_left)
              (le_of_eq (show pullback.lift f₀ f₁ hs ⁻¹ᵁ (pullback.snd σ σ ⁻¹ᵁ (r ⁻¹ᵁ V)) =
                f₁ ⁻¹ᵁ (r ⁻¹ᵁ V) by
                simp only [← Scheme.Hom.comp_preimage, ← Category.assoc, pullback.lift_snd])))
            (r.appLE V (r ⁻¹ᵁ V) le_rfl (Scheme.Modules.Hom.app i.ker.sheafι V φ)) -
          f₀.appLE (r ⁻¹ᵁ V) (pullback.lift f₀ f₁ hs ⁻¹ᵁ
              ((pullback.snd σ σ ⁻¹ᵁ (r ⁻¹ᵁ V)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (r ⁻¹ᵁ V))))
            (le_trans (Set.preimage_mono inf_le_right)
              (le_of_eq (show pullback.lift f₀ f₁ hs ⁻¹ᵁ (pullback.fst σ σ ⁻¹ᵁ (r ⁻¹ᵁ V)) =
                f₀ ⁻¹ᵁ (r ⁻¹ᵁ V) by
                simp only [← Scheme.Hom.comp_preimage, ← Category.assoc, pullback.lift_fst])))
            (r.appLE V (r ⁻¹ᵁ V) le_rfl (Scheme.Modules.Hom.app i.ker.sheafι V φ)) ∧
        (((PB g).map dh ≫ (PB g).map Δ) ≫ conormalCartesianMap cart).app O
          (g.pullbackSectionsLE ((PB h).obj i.conormal.obj) (h ⁻¹ᵁ (i ⁻¹ᵁ V)) O
            (by simpa [AlgebraicGeometry.Scheme.Hom.comp_preimage] using hO)
            (h.pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ V) (h ⁻¹ᵁ (i ⁻¹ᵁ V)) le_rfl
              (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv _
                (i.pullbackSections i.ker.sheaf V φ)))) =
          Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv O
            (j.pullbackSectionsLE j.ker.sheaf _ O hO' zz)) :
    ((PB g).map (dh ≫ Δ)) ≫ conormalCartesianMap cart =
      ((PB g).map (conormalSquareMap sq₁' - conormalSquareMap sq₀')) ≫
        conormalCartesianMap cart := by
    apply pullback_conormal_hom_ext_pullbackSections
    intro V φ O hO
    set Uzz : (W').Opens := pullback.lift (f₀) (f₁) hs ⁻¹ᵁ
      ((pullback.snd σ σ ⁻¹ᵁ (r ⁻¹ᵁ V)) ⊓
        (pullback.fst σ σ ⁻¹ᵁ (r ⁻¹ᵁ V))) with hUzzdef
    have hsqdiag : j ≫ pullback.lift (f₀) (f₁) hs =
        (j ≫ f₀) ≫ pullback.diagonal σ := by
      apply pullback.hom_ext
      · simp [pullback.diagonal, pullback.lift, Category.assoc]
      · simpa [pullback.diagonal, pullback.lift, Category.assoc] using hf.symm
    have e1 : j ≫ pullback.lift (f₀) (f₁) hs ≫
          pullback.snd σ σ ≫ r =
        (g ≫ h) ≫ i := by
      calc j ≫ pullback.lift (f₀) (f₁) hs ≫
            pullback.snd σ σ ≫ r
          = (j ≫ pullback.lift (f₀) (f₁) hs) ≫
            pullback.snd σ σ ≫ r :=
          (Category.assoc _ _ _).symm
        _ = ((j ≫ f₀) ≫ pullback.diagonal σ) ≫
            pullback.snd σ σ ≫ r := by
          rw [hsqdiag]
        _ = (j ≫ f₀) ≫ r := by simp [Category.assoc]
        _ = (g ≫ h) ≫ i := comm₀.symm
    have e2 : j ≫ pullback.lift (f₀) (f₁) hs ≫
          pullback.fst σ σ ≫ r =
        (g ≫ h) ≫ i := by
      calc j ≫ pullback.lift (f₀) (f₁) hs ≫
            pullback.fst σ σ ≫ r
          = (j ≫ pullback.lift (f₀) (f₁) hs) ≫
            pullback.fst σ σ ≫ r :=
          (Category.assoc _ _ _).symm
        _ = ((j ≫ f₀) ≫ pullback.diagonal σ) ≫
            pullback.fst σ σ ≫ r := by
          rw [hsqdiag]
        _ = (j ≫ f₀) ≫ r := by simp [Category.assoc]
        _ = (g ≫ h) ≫ i := comm₀.symm
    have hOzz : O ≤ j ⁻¹ᵁ Uzz := by
      simp only [hUzzdef, ← Scheme.Hom.comp_preimage,
        AlgebraicGeometry.Scheme.Hom.preimage_inf, e1, e2]
      rw [Scheme.Hom.comp_preimage]
      exact le_inf hO hO
    obtain ⟨zz, hzzι, hzzsec⟩ := hδSec V φ O hO hOzz
    have hle₁ : Uzz ≤ (r' ≫ q₁) ⁻¹ᵁ V := by
      have e1' : pullback.lift (f₀) (f₁) hs ⁻¹ᵁ
            (pullback.snd σ σ ⁻¹ᵁ (r ⁻¹ᵁ V)) =
          (r' ≫ q₁) ⁻¹ᵁ V := by
        simp only [← Scheme.Hom.comp_preimage, ← Category.assoc, pullback.lift_snd, hliftEq₁]
      calc Uzz ≤ pullback.lift (f₀) (f₁) hs ⁻¹ᵁ
              (pullback.snd σ σ ⁻¹ᵁ (r ⁻¹ᵁ V)) := by
            rw [hUzzdef, AlgebraicGeometry.Scheme.Hom.preimage_inf]
            exact inf_le_left
        _ = (r' ≫ q₁) ⁻¹ᵁ V := e1'
    have hle₀ : Uzz ≤ (r' ≫ q₀) ⁻¹ᵁ V := by
      have e2' : pullback.lift (f₀) (f₁) hs ⁻¹ᵁ
            (pullback.fst σ σ ⁻¹ᵁ (r ⁻¹ᵁ V)) =
          (r' ≫ q₀) ⁻¹ᵁ V := by
        simp only [← Scheme.Hom.comp_preimage, ← Category.assoc, pullback.lift_fst, hliftEq₀]
      calc Uzz ≤ pullback.lift (f₀) (f₁) hs ⁻¹ᵁ
              (pullback.fst σ σ ⁻¹ᵁ (r ⁻¹ᵁ V)) := by
            rw [hUzzdef, AlgebraicGeometry.Scheme.Hom.preimage_inf]
            exact inf_le_right
        _ = (r' ≫ q₀) ⁻¹ᵁ V := e2'
    have hO₁ : O ≤ j ⁻¹ᵁ ((r' ≫ q₁) ⁻¹ᵁ V) :=
      le_trans hOzz (Set.preimage_mono hle₁)
    have hO₀ : O ≤ j ⁻¹ᵁ ((r' ≫ q₀) ⁻¹ᵁ V) :=
      le_trans hOzz (Set.preimage_mono hle₀)
    obtain ⟨w₁, hw₁ι, hw₁sec⟩ := conormalSquareMap_comp_cartesianMap_app_pullbackSections
      (sq₁') cart V φ O hO hO₁
    obtain ⟨w₀, hw₀ι, hw₀sec⟩ := conormalSquareMap_comp_cartesianMap_app_pullbackSections
      (sq₀') cart V φ O hO hO₀
    have hzz_eq : zz = j.ker.sheaf.presheaf.map (homOfLE hle₁).op w₁ -
        j.ker.sheaf.presheaf.map (homOfLE hle₀).op w₀ := by
      apply Scheme.IdealSheafData.sheafι_app_injective
      simp only [map_sub]
      rw [hzzι]
      congr 1
      · have e1 := PresheafOfModules.naturality_apply j.ker.sheafι.val (homOfLE hle₁).op w₁
        have e2 := congrArg (fun ψ : Γ(P, V) ⟶ Γ(W', Uzz) =>
          ConcreteCategory.hom ψ (Scheme.Modules.Hom.app i.ker.sheafι V φ))
          (Scheme.Hom.appLE_map (r' ≫ q₁) le_rfl (homOfLE hle₁).op)
        simp only [CategoryTheory.ConcreteCategory.comp_apply] at e2
        calc (f₁).appLE (r ⁻¹ᵁ V) Uzz
              (le_trans (Set.preimage_mono inf_le_left)
                (le_of_eq (show pullback.lift f₀ f₁ hs ⁻¹ᵁ (pullback.snd σ σ ⁻¹ᵁ (r ⁻¹ᵁ V)) =
                  f₁ ⁻¹ᵁ (r ⁻¹ᵁ V) by
                  simp only [← Scheme.Hom.comp_preimage, ← Category.assoc, pullback.lift_snd])))
              ((r).appLE V (r ⁻¹ᵁ V) le_rfl (Scheme.Modules.Hom.app i.ker.sheafι V φ))
            = (r' ≫ q₁).appLE V Uzz hle₁
                (Scheme.Modules.Hom.app i.ker.sheafι V φ) := by
              simp only [← CategoryTheory.ConcreteCategory.comp_apply]
              rw [Scheme.Hom.appLE_comp_appLE]
              congr 2
              try congr 1
              try exact hliftEq₁
          _ = (W').presheaf.map (homOfLE hle₁).op
                (Scheme.Modules.Hom.app j.ker.sheafι ((r' ≫ q₁) ⁻¹ᵁ V) w₁) := by
              rw [hw₁ι]
              exact e2.symm
          _ = Scheme.Modules.Hom.app j.ker.sheafι _
                (j.ker.sheaf.presheaf.map (homOfLE hle₁).op w₁) :=
              e1.symm
      · have e1 := PresheafOfModules.naturality_apply j.ker.sheafι.val (homOfLE hle₀).op w₀
        have e2 := congrArg (fun ψ : Γ(P, V) ⟶ Γ(W', Uzz) =>
          ConcreteCategory.hom ψ (Scheme.Modules.Hom.app i.ker.sheafι V φ))
          (Scheme.Hom.appLE_map (r' ≫ q₀) le_rfl (homOfLE hle₀).op)
        simp only [CategoryTheory.ConcreteCategory.comp_apply] at e2
        calc (f₀).appLE (r ⁻¹ᵁ V) Uzz
              (le_trans (Set.preimage_mono inf_le_right)
                (le_of_eq (show pullback.lift f₀ f₁ hs ⁻¹ᵁ (pullback.fst σ σ ⁻¹ᵁ (r ⁻¹ᵁ V)) =
                  f₀ ⁻¹ᵁ (r ⁻¹ᵁ V) by
                  simp only [← Scheme.Hom.comp_preimage, ← Category.assoc, pullback.lift_fst])))
              ((r).appLE V (r ⁻¹ᵁ V) le_rfl (Scheme.Modules.Hom.app i.ker.sheafι V φ))
            = (r' ≫ q₀).appLE V Uzz hle₀
                (Scheme.Modules.Hom.app i.ker.sheafι V φ) := by
              simp only [← CategoryTheory.ConcreteCategory.comp_apply]
              rw [Scheme.Hom.appLE_comp_appLE]
              congr 2
              try congr 1
              try exact hliftEq₀
          _ = (W').presheaf.map (homOfLE hle₀).op
                (Scheme.Modules.Hom.app j.ker.sheafι ((r' ≫ q₀) ⁻¹ᵁ V) w₀) := by
              rw [hw₀ι]
              exact e2.symm
          _ = Scheme.Modules.Hom.app j.ker.sheafι _
                (j.ker.sheaf.presheaf.map (homOfLE hle₀).op w₀) :=
              e1.symm
    have hker : ∀ (hzz : O ≤ j ⁻¹ᵁ Uzz),
        j.pullbackSectionsLE j.ker.sheaf Uzz O hzz zz =
          j.pullbackSectionsLE j.ker.sheaf ((r' ≫ q₁) ⁻¹ᵁ V) O hO₁ w₁ -
            j.pullbackSectionsLE j.ker.sheaf ((r' ≫ q₀) ⁻¹ᵁ V) O hO₀ w₀ := by
      intro hzz
      rw [← Scheme.Hom.pullbackSectionsLE_map j j.ker.sheaf _ O hO₁ (homOfLE hle₁) hzz w₁,
        ← Scheme.Hom.pullbackSectionsLE_map j j.ker.sheaf _ O hO₀ (homOfLE hle₀) hzz w₀,
        hzz_eq]
      simp only [Scheme.Hom.pullbackSectionsLE_apply, map_sub]
    have hsub : Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv O
          (j.pullbackSectionsLE j.ker.sheaf ((r' ≫ q₁) ⁻¹ᵁ V) O hO₁ w₁ -
            j.pullbackSectionsLE j.ker.sheaf ((r' ≫ q₀) ⁻¹ᵁ V) O hO₀ w₀) =
        Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv O
            (j.pullbackSectionsLE j.ker.sheaf ((r' ≫ q₁) ⁻¹ᵁ V) O hO₁ w₁) -
          Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv O
            (j.pullbackSectionsLE j.ker.sheaf ((r' ≫ q₀) ⁻¹ᵁ V) O hO₀ w₀) := by
      simp only [map_sub]
    simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.ConcreteCategory.comp_apply] at hw₁sec hw₀sec
    rw [Functor.map_comp, hzzsec]
    conv_rhs => simp only [CategoryTheory.Functor.map_sub, Scheme.Modules.Hom.sub_app,
      Scheme.Modules.Hom.comp_app, CategoryTheory.ConcreteCategory.comp_apply,
      AddCommGrpCat.hom_sub, AddMonoidHom.sub_apply, map_sub, Pi.sub_apply]
    rw [hw₁sec, hw₀sec, ← hsub, hker]

set_option backward.isDefEq.respectTransparency false in
/-- Per-chart step for the geometric chain: on one affine chart, the pulled-back
composite of the differential with the difference equals the pulled-back difference
of the two conormal square maps, given the chart identification compatibility, the
local diagonal difference formula, and the chart formula for the pulled-back
difference. -/
theorem geometricChainLeft_hmap_chart {R : CommRingCat.{0}} {W W' Z P P' U U' : Scheme.{0}}
    [IsAffine W] [IsAffine W']
    (σ : W ⟶ Spec R) [hW : W.Over (Spec R)]
    {i : U ⟶ P} [IsClosedImmersion i] {i' : U' ⟶ P'} [IsClosedImmersion i']
    {h : U' ⟶ U} {Ω : P.Modules}
    (d : i.conormal.obj ⟶ (PB i).obj Ω)
    {r : W ⟶ P} {r' : W' ⟶ P'} {j : Z ⟶ W'} {g : Z ⟶ U'} [IsClosedImmersion j] [Flat r']
    (cart : IsPullback j g r' i')
    {f₀ f₁ : W' ⟶ W} (hs : f₀ ≫ σ = f₁ ≫ σ) (hf : j ≫ f₀ = j ≫ f₁)
    (comm : (g ≫ h) ≫ i = (j ≫ f₀) ≫ r)
    (chartIsoAt : (PB r).obj Ω ≅ W.relativeDifferentials R)
    (hcomp : (PB (pullback.snd r i)).map d ≫
        (Scheme.Modules.pullbackComp (pullback.snd r i) i).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr (IsPullback.of_hasPullback r i).w.symm).hom.app Ω ≫
        (Scheme.Modules.pullbackComp (pullback.fst r i) r).inv.app Ω ≫
        (PB (pullback.fst r i)).map chartIsoAt.hom =
      conormalCartesianMap (IsPullback.of_hasPullback r i) ≫
        (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := R)
          (pullback.fst r i))).choose)
    (Δ : (PB h).obj ((PB i).obj Ω) ⟶ i'.conormal.obj)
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
    (hchartΔ : (PB g).map Δ ≫ conormalCartesianMap cart =
      (Scheme.Modules.pullbackComp g h).hom.app ((PB i).obj Ω) ≫
        (Scheme.Modules.pullbackComp (g ≫ h) i).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr comm).hom.app Ω ≫
        (Scheme.Modules.pullbackComp (j ≫ f₀) r).inv.app Ω ≫
        (Scheme.Modules.pullbackComp j f₀).inv.app ((PB r).obj Ω) ≫
        (PB j).map ((PB f₀).map chartIsoAt.hom) ≫ Δlocal)
    {q₀ q₁ : P' ⟶ P}
    (hliftEq₁ : f₁ ≫ r = r' ≫ q₁) (hliftEq₀ : f₀ ≫ r = r' ≫ q₀)
    (sq₁' : i' ≫ q₁ = h ≫ i) (sq₀' : i' ≫ q₀ = h ≫ i) :
    (PB g).map ((PB h).map d ≫ Δ) =
      (PB g).map (conormalSquareMap sq₁' - conormalSquareMap sq₀') := by
  have hiso : IsIso (conormalCartesianMap cart) :=
    relativeAmbientDifferenceFlatConormalIso cart
  apply (@cancel_mono _ _ _ _ _ (conormalCartesianMap cart)
    (@IsIso.mono_of_iso _ _ _ _ _ hiso) _ _).1
  exact geometricChainLeft_assembly cart hs hf comm hliftEq₁ hliftEq₀ sq₁' sq₀'
    ((PB h).map d) Δ
    (fun V φ O hO hO' =>
      @relativeAmbientDifferenceGeometricChainLeft_chartSection R W W' Z P P' U U' _ _ σ _ i _ i' _
        h Ω d r r' j g _ cart f₀ f₁ hs hf comm chartIsoAt hcomp Δ eDiag heDiag Δlocal sqdiag
        hform hchartΔ V φ O hO hO')

set_option backward.isDefEq.respectTransparency false in
@[blueprint "relative_ambient_difference_geometric_chain_left"]
theorem relativeAmbientDifferenceGeometricChainLeft
    {B : Scheme.{0}} (S : StackOver B) (hS : IsAlgebraicStack S.X)
    (P P' U U' : Over B)
    (p : (schemeStack P.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (p' : (schemeStack P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hp' : IsRepresentableWith (HoldsViaSome @Smooth) p')
    (i : U ⟶ P) (i' : U' ⟶ P') (h : U' ⟶ U) (q₀ q₁ : P' ⟶ P)
    [IsClosedImmersion i.left] [IsClosedImmersion i'.left] [Etale h.left]
    [Smooth q₀.left] [Smooth q₁.left]
    (overS₀ :
      (show (schemeStack P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
        (schemeStackMap q₀.left).vcomp p) ≅ p')
    (overS₁ :
      (show (schemeStack P'.left).toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
        (schemeStackMap q₁.left).vcomp p) ≅ p')
    (sq₀ : i' ≫ q₀ = h ≫ i) (sq₁ : i' ≫ q₁ = h ≫ i)
    (agreeOverS :
      ∀ (T : Scheme.{0}) (t : T ⟶ U'.left),
        let b := LocallyDiscrete.mk (op T)
        let x := (show ULift.{1} (Discrete (T ⟶ P'.left)) from ⟨⟨t ≫ i'.left⟩⟩)
        let x₀ := ((schemeStackMap q₀.left).app b).toFunctor.obj x
        let x₁ := ((schemeStackMap q₁.left).app b).toFunctor.obj x
        ∃ e : x₀ = x₁,
          (overS₀.hom.as.app b).toNatTrans.app x =
            (p.app b).toFunctor.map (eqToHom e) ≫ (overS₁.hom.as.app b).toNatTrans.app x)
    (a : SmoothAtlas S.X.toSchPseudofunctor) :
    let M := chooseAmbientDifferenceModels S hS P P' U U' p p' hp hp' i i' h q₀ q₁ overS₀ overS₁ sq₀ sq₁ a
    let geom := IsGeometricRelativeAmbientDifference (p := p) (p' := p')
      i.left i'.left h.left M.Ω M.chartIso
    let c₀ := conormalSquareMap (i := i.left) (i' := i'.left) (h := h.left)
      (q := q₀.left) (congrArg Over.Hom.left sq₀)
    let c₁ := conormalSquareMap (i := i.left) (i' := i'.left) (h := h.left)
      (q := q₁.left) (congrArg Over.Hom.left sq₁)
    let dh := (PB h.left).map M.d
    ∀ (Δ : (PB h.left).obj ((PB i.left).obj M.Ω) ⟶ (Scheme.Hom.conormal i'.left).obj),
      geom q₀.left q₁.left overS₀ overS₁ Δ →
      dh ≫ Δ = c₁ - c₀ := by
  intro M geom c₀ c₁ dh Δ hΔ
  dsimp only [geom] at hΔ
  rw [IsGeometricRelativeAmbientDifference_eq] at hΔ
  rcases hΔ with ⟨_, _, _, ⟨a₀, hcover⟩, hLocal⟩
  choose R V eV k hk v hv hvs W W' hW hW' x x' hx hx' r s er es r' er' f₀ f₁ hCoverSpec
    using hcover.exists_chart
  let Z : U'.left → Scheme.{0} := fun z => pullback (r' z) i'.left
  let g : ∀ z : U'.left, Z z ⟶ U'.left := fun z => pullback.snd (r' z) i'.left
  have hchart (z : U'.left) :
      Flat (r' z) ∧ Flat (g z) ∧ LocallyOfFinitePresentation (g z) := by
    exact relativeAmbientDifferenceChartFppf (i' := i'.left) (v z) (hvs z)
      (x' z) (hx' z) (r' z) (er' z)
  have hmap (z : U'.left) :
      (PB (g z)).map (dh ≫ Δ) = (PB (g z)).map (c₁ - c₀) := by
    rcases hCoverSpec z with ⟨hlift₀, hlift₁, hs, hf, hcomm₀, -⟩
    letI : IsAffine (W z) := hW z
    letI : IsAffine (W' z) := hW' z
    letI : Flat (r' z) := (hchart z).1
    let j := pullback.fst (r' z) i'.left
    let cart : IsPullback j (g z) (r' z) i'.left :=
      IsPullback.of_hasPullback (r' z) i'.left
    rcases hLocal (R z) (V z) (eV z) (v z) (hvs z) (W z) (W' z)
        (x z) (x' z) (hx z) (hx' z) (r z) (s z) (er z) (es z)
        (r' z) (er' z) (f₀ z) (f₁ z) hlift₀ hlift₁ hs hf with
      ⟨commL, -, hchartΔ⟩
    have hliftEq₀ : f₀ z ≫ r z = r' z ≫ q₀.left :=
      relativeAmbientAtlasLift_fst_eq p p' (v z) q₀.left overS₀ (x z) (x' z)
        (r z) (s z) (er z) (r' z) (er' z) (f₀ z) hlift₀
    have hliftEq₁ : f₁ z ≫ r z = r' z ≫ q₁.left :=
      relativeAmbientAtlasLift_fst_eq p p' (v z) q₁.left overS₁ (x z) (x' z)
        (r z) (s z) (er z) (r' z) (er' z) (f₁ z) hlift₁
    have hM : IsChosenAmbientDifferenceModels S hS P P' U U' p p' hp hp' i i' h
        q₀ q₁ overS₀ overS₁ sq₀ sq₁ a
        (chooseAmbientDifferenceModels S hS P P' U U' p p' hp hp' i i' h q₀ q₁
          overS₀ overS₁ sq₀ sq₁ a) :=
      (existsChosenAmbientDifferenceModels S hS P P' U U' p p' hp hp' i i' h q₀ q₁
        overS₀ overS₁ sq₀ sq₁ a).choose_spec
    have aux : ∀ (Ω : P.left.Modules) (Ω' : P'.left.Modules)
        (chartIso : RelativeAmbientCotangentCharts p Ω)
        (chartIso' : RelativeAmbientCotangentCharts p' Ω')
        (d : i.left.conormal.obj ⟶ (PB i.left).obj Ω)
        (d' : i'.left.conormal.obj ⟶ (PB i'.left).obj Ω')
        (diff₀ diff₁ : (PB h.left).obj ((PB i.left).obj Ω) ⟶ (PB i'.left).obj Ω'),
        IsChosenAmbientDifferenceModels S hS P P' U U' p p' hp hp' i i' h q₀ q₁
          overS₀ overS₁ sq₀ sq₁ a ⟨Ω, Ω', chartIso, chartIso', d, d', diff₀, diff₁⟩ →
        ∃ (aV : SmoothAtlas (schemeStack (V z)).toSchPseudofunctor),
          letI : (W z).Over (Spec (R z)) := ⟨s z ≫ (eV z).hom⟩
          (PB (pullback.snd (r z) i.left)).map d ≫
              (Scheme.Modules.pullbackComp (pullback.snd (r z) i.left) i.left).hom.app Ω ≫
              (Scheme.Modules.pullbackCongr
                (IsPullback.of_hasPullback (r z) i.left).w.symm).hom.app Ω ≫
              (Scheme.Modules.pullbackComp (pullback.fst (r z) i.left) (r z)).inv.app Ω ≫
              (PB (pullback.fst (r z) i.left)).map
                (chartIso.isoAt (R z) (V z) (eV z) (v z) (hvs z) (W z) (x z) (hx z)
                  (r z) (s z) (er z) (es z)).hom =
            conormalCartesianMap (IsPullback.of_hasPullback (r z) i.left) ≫
              (ExistsUnique.exists
                (existsOrdinaryConormalDifferential (R := R z)
                  (pullback.fst (r z) i.left))).choose := by
      intro Ω Ω' chartIso chartIso' d d' diff₀ diff₁ hM'
      obtain ⟨_, _, model, _, hcompat, _, _, _⟩ := hM'.compatible
      haveI := derivedSheafLocallySmall.{1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (SS P.left)))
      letI locP : HasDerivedCategory.{1}
          (SheafOfModules.{1}
            (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (SS P.left)))) :=
        MorphismProperty.hasLocalizationOfLocallySmall
          (HomologicalComplex.quasiIso (SheafOfModules.{1}
            (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (SS P.left))))
            (ComplexShape.up ℤ))
          (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
      obtain ⟨aV, law⟩ := hcompat.compatible (R z) (V z) (eV z) (v z) (hvs z)
        (W z) (x z) (hx z) (r z) (s z) (er z) (es z)
      exact ⟨aV, law.conormal_comp⟩
    obtain ⟨aV, hcomp⟩ := aux M.Ω M.Ω' M.chartIso M.chartIso' M.d M.d' M.diff₀ M.diff₁ hM
    obtain ⟨eDiag, heDiag, hformΔ, -⟩ :=
      (affineRelativeDiagonalDifference (R z) (s z ≫ (eV z).hom) (f₀ z) (f₁ z) j
        hs hf).exists.choose_spec
    letI : (W z).Over (Spec (R z)) := ⟨s z ≫ (eV z).hom⟩
    have heDiag' : ∀ (a0 : Γ(W z, ⊤))
        (z0 : Γ((pullback.diagonal (s z ≫ (eV z).hom)).ker.sheaf, ⊤)),
        (pullback.diagonal (s z ≫ (eV z).hom)).ker.sheafι.app ⊤ z0 =
            (pullback.snd (s z ≫ (eV z).hom) (s z ≫ (eV z).hom)).appTop a0 -
              (pullback.fst (s z ≫ (eV z).hom) (s z ≫ (eV z).hom)).appTop a0 →
        eDiag.hom.app ⊤ (((W z).universalDerivation (R z)).d a0) =
          Scheme.Modules.Hom.app
            (pullback.diagonal (s z ≫ (eV z).hom)).conormalObjIsoPullbackKer.inv ⊤
            ((pullback.diagonal (s z ≫ (eV z).hom)).pullbackSectionsLE
              (pullback.diagonal (s z ≫ (eV z).hom)).ker.sheaf ⊤ ⊤ (by simp) z0) := by
      intro a0 z0 hz0
      obtain ⟨z1, hz1ι, hz1sec⟩ := heDiag a0
      have hz01 : z0 = z1 :=
        (Scheme.IdealSheafData.sheafι_app_injective _ ⊤) (hz0.trans hz1ι.symm)
      rw [hz01]
      exact hz1sec
    have hsqdiag : j ≫ pullback.lift (f₀ z) (f₁ z) hs =
        (j ≫ f₀ z) ≫ pullback.diagonal (s z ≫ (eV z).hom) := by
      apply pullback.hom_ext
      · simp [pullback.diagonal, pullback.lift, Category.assoc]
      · simpa [pullback.diagonal, pullback.lift, Category.assoc] using hf.symm
    exact geometricChainLeft_hmap_chart (s z ≫ (eV z).hom) M.d cart hs hf commL
      (M.chartIso.isoAt (R z) (V z) (eV z) (v z) (hvs z) (W z) (x z) (hx z) (r z) (s z)
        (er z) (es z)) hcomp Δ eDiag heDiag'
      (affineRelativeDiagonalDifference (R z) (s z ≫ (eV z).hom) (f₀ z) (f₁ z) j
        hs hf).exists.choose hsqdiag hformΔ hchartΔ hliftEq₁ hliftEq₀
      (congrArg Over.Hom.left sq₁) (congrArg Over.Hom.left sq₀)
  have hfppf (z : U'.left) : Flat (g z) ∧ LocallyOfFinitePresentation (g z) :=
    ⟨(hchart z).2.1, (hchart z).2.2⟩
  have hpoints : ∀ z : U'.left, ∃ z' : U'.left, ∃ w : Z z', g z' w = z := by
    intro z
    rcases hCoverSpec z with ⟨_, _, _, _, _, hz⟩
    obtain ⟨w, hw⟩ := (hz : z ∈ Set.range (g z))
    exact ⟨z, w, hw⟩
  let chartCover : U'.left.Cover Scheme.fppfPrecoverage :=
    Scheme.Cover.mkOfCovers U'.left Z g hpoints (fun z => hfppf z)
  have hcoverFppf : Sieve.ofArrows Z g ∈ Scheme.fppfTopology U'.left := by
    change Sieve.ofArrows chartCover.X chartCover.f ∈ Scheme.fppfTopology U'.left
    exact chartCover.mem_grothendieckTopology
  have hcoverFpqc : Sieve.ofArrows Z g ∈ Scheme.fpqcTopology U'.left :=
    Scheme.fppfTopology_le_fpqcTopology U'.left hcoverFppf
  letI : (i'.left.ker.sheaf).IsQuasicoherent := inferInstance
  have hqc : (Scheme.Hom.conormal i'.left).obj.IsQuasicoherent := i'.left.conormal.property
  letI : (Scheme.Hom.conormal i'.left).obj.IsQuasicoherent := hqc
  exact Scheme.Modules.Hom.ext_of_fpqc (dh ≫ Δ) (c₁ - c₀) g hcoverFpqc hmap


end HodgeAtoms.Stack
