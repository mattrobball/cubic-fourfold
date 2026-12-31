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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.affine_diagonal_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_conormal_differential

public noncomputable section

open CategoryTheory Bicategory Pseudofunctor AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "PB" f:arg => Scheme.Modules.pullback f

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Along an equality of scheme morphisms, the inverse pullback comparison carries a
pulled-back section to the pulled-back section along the other morphism. -/
theorem pullbackCongr_inv_app_pullbackSectionsLE {X Y : Scheme.{u}} {f f' : X ⟶ Y} (h : f = f')
    (M : Y.Modules) (U : Y.Opens) (V : X.Opens) (hV : V ≤ f' ⁻¹ᵁ U) (hV' : V ≤ f ⁻¹ᵁ U)
    (s : Γ(M, U)) :
    ((Scheme.Modules.pullbackCongr h).inv.app M).app V (f'.pullbackSectionsLE M U V hV s) =
      f.pullbackSectionsLE M U V hV' s := by
  rw [← Scheme.Hom.pullbackSectionsLE_congr f M U V hV' h s]
  have h2 := congrArg (fun φ => Scheme.Modules.Hom.app φ V (f.pullbackSectionsLE M U V hV' s))
    (Iso.hom_inv_id ((Scheme.Modules.pullbackCongr h).app M))
  rw [Scheme.Modules.Hom.comp_app] at h2
  simpa only [CategoryTheory.ConcreteCategory.comp_apply, CategoryTheory.Iso.app_hom,
    CategoryTheory.Iso.app_inv, Scheme.Modules.Hom.id_app,
    CategoryTheory.ConcreteCategory.id_apply] using h2

set_option backward.isDefEq.respectTransparency false in
/-- Pasting of pullback comparisons around two commutative squares sharing a corner:
transport between the two iterated pullbacks factors through the corner pullback. -/
theorem pullbackCompTransport_commSq {P U U' W W' Z : Scheme.{u}} {i : U ⟶ P} {h : U' ⟶ U}
    {Ω : P.Modules} {r : W ⟶ P} {j : Z ⟶ W'} {g : Z ⟶ U'} {f₀ : W' ⟶ W}
    (comm : (g ≫ h) ≫ i = (j ≫ f₀) ≫ r) :
    (Scheme.Modules.pullbackComp (g ≫ h) i).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr comm).hom.app Ω ≫
        (Scheme.Modules.pullbackComp (j ≫ f₀) r).inv.app Ω =
      (Scheme.Modules.pullbackCongr
          (pullback.lift_snd (j ≫ f₀) (g ≫ h) comm.symm)).inv.app ((PB i).obj Ω) ≫
        (Scheme.Modules.pullbackComp (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm)
          (pullback.snd r i)).inv.app ((PB i).obj Ω) ≫
        (PB (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm)).map
          ((Scheme.Modules.pullbackComp (pullback.snd r i) i).hom.app Ω ≫
            (Scheme.Modules.pullbackCongr (IsPullback.of_hasPullback r i).w.symm).hom.app Ω ≫
            (Scheme.Modules.pullbackComp (pullback.fst r i) r).inv.app Ω) ≫
        (Scheme.Modules.pullbackComp (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm)
          (pullback.fst r i)).hom.app ((PB r).obj Ω) ≫
        (Scheme.Modules.pullbackCongr
          (pullback.lift_fst (j ≫ f₀) (g ≫ h) comm.symm)).hom.app ((PB r).obj Ω) := by
  have hTZiso : ∀ (U : P.Opens) (sΩ : Γ(Ω, U)) (O' : Z.Opens)
      (hO' : O' ≤ (g ≫ h) ⁻¹ᵁ (i ⁻¹ᵁ U)),
      ((Scheme.Modules.pullbackComp (j ≫ f₀) r).inv.app Ω).app O'
        (((Scheme.Modules.pullbackCongr comm).hom.app Ω).app O'
          (((Scheme.Modules.pullbackComp (g ≫ h) i).hom.app Ω).app O'
            ((g ≫ h).pullbackSectionsLE ((PB i).obj Ω) (i ⁻¹ᵁ U) O' hO'
              (i.pullbackSectionsLE Ω U (i ⁻¹ᵁ U) le_rfl sΩ)))) =
      (j ≫ f₀).pullbackSectionsLE ((PB r).obj Ω) (r ⁻¹ᵁ U) O'
        (le_trans hO' (le_of_eq (show (g ≫ h) ⁻¹ᵁ (i ⁻¹ᵁ U) = (j ≫ f₀) ⁻¹ᵁ (r ⁻¹ᵁ U) by
          simp only [← Scheme.Hom.comp_preimage, comm])))
        (r.pullbackSectionsLE Ω U (r ⁻¹ᵁ U) le_rfl sΩ) := by
    intro U sΩ O' hO'
    calc ((Scheme.Modules.pullbackComp (j ≫ f₀) r).inv.app Ω).app O'
          (((Scheme.Modules.pullbackCongr comm).hom.app Ω).app O'
            (((Scheme.Modules.pullbackComp (g ≫ h) i).hom.app Ω).app O'
              ((g ≫ h).pullbackSectionsLE ((PB i).obj Ω) (i ⁻¹ᵁ U) O' hO'
                (i.pullbackSectionsLE Ω U (i ⁻¹ᵁ U) le_rfl sΩ))))
        = ((Scheme.Modules.pullbackComp (g ≫ h) i).hom.app Ω ≫
            (Scheme.Modules.pullbackCongr comm).hom.app Ω ≫
            (Scheme.Modules.pullbackComp (j ≫ f₀) r).inv.app Ω).app O'
            ((g ≫ h).pullbackSectionsLE ((PB i).obj Ω) (i ⁻¹ᵁ U) O' hO'
              (i.pullbackSectionsLE Ω U (i ⁻¹ᵁ U) le_rfl sΩ)) := by
          simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.ConcreteCategory.comp_apply]
      _ = (j ≫ f₀).pullbackSectionsLE ((PB r).obj Ω) (r ⁻¹ᵁ U) O'
            (le_trans hO' (le_of_eq (show (g ≫ h) ⁻¹ᵁ (i ⁻¹ᵁ U) =
              (j ≫ f₀) ⁻¹ᵁ (r ⁻¹ᵁ U) by
              simp only [← Scheme.Hom.comp_preimage, comm])))
            (r.pullbackSectionsLE Ω U (r ⁻¹ᵁ U) le_rfl sΩ) := by
          rw [← Scheme.Modules.pullbackCompIsoOfCommSq_hom_app (sq := ⟨comm⟩),
            Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE]
  apply (cancel_epi ((Scheme.Modules.pullbackComp (g ≫ h) i).inv.app Ω)).1
  apply Scheme.Modules.pullback_hom_ext
  intro U sΩ
  simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.ConcreteCategory.comp_apply]
  rw [Scheme.Hom.pullbackSections_comp]
  simp only [← Scheme.Hom.pullbackSectionsLE_self]
  simp only [← Scheme.Hom.comp_preimage]
  have stepNat : ((PB (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm)).map
        ((Scheme.Modules.pullbackComp (pullback.snd r i) i).hom.app Ω ≫
          (Scheme.Modules.pullbackCongr (IsPullback.of_hasPullback r i).w.symm).hom.app Ω ≫
          (Scheme.Modules.pullbackComp (pullback.fst r i) r).inv.app Ω)).app
        (((g ≫ h) ≫ i) ⁻¹ᵁ U)
        ((pullback.lift (j ≫ f₀) (g ≫ h) comm.symm).pullbackSectionsLE
          ((PB (pullback.snd r i)).obj ((PB i).obj Ω)) ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ U))
          (((g ≫ h) ≫ i) ⁻¹ᵁ U)
          (le_of_eq (show ((g ≫ h) ≫ i) ⁻¹ᵁ U = (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm) ⁻¹ᵁ ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ U)) by simp only [← Scheme.Hom.comp_preimage, ← Category.assoc, pullback.lift_snd]))
          ((pullback.snd r i).pullbackSectionsLE ((PB i).obj Ω) (i ⁻¹ᵁ U)
            ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ U)) le_rfl
            (i.pullbackSectionsLE Ω U (i ⁻¹ᵁ U) le_rfl sΩ))) =
      (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm).pullbackSectionsLE
        ((PB (pullback.fst r i)).obj ((PB r).obj Ω)) ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ U))
        (((g ≫ h) ≫ i) ⁻¹ᵁ U)
        (le_of_eq (show ((g ≫ h) ≫ i) ⁻¹ᵁ U = (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm) ⁻¹ᵁ ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ U)) by simp only [← Scheme.Hom.comp_preimage, ← Category.assoc, pullback.lift_snd]))
        (((Scheme.Modules.pullbackComp (pullback.snd r i) i).hom.app Ω ≫
          (Scheme.Modules.pullbackCongr (IsPullback.of_hasPullback r i).w.symm).hom.app Ω ≫
          (Scheme.Modules.pullbackComp (pullback.fst r i) r).inv.app Ω).app
          ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ U))
          ((pullback.snd r i).pullbackSectionsLE ((PB i).obj Ω) (i ⁻¹ᵁ U)
            ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ U)) le_rfl
            (i.pullbackSectionsLE Ω U (i ⁻¹ᵁ U) le_rfl sΩ))) :=
    Scheme.Hom.pullbackSectionsLE_naturality _ _ _ _ _ _ _
  calc ((Scheme.Modules.pullbackComp (j ≫ f₀) r).inv.app Ω).app (((g ≫ h) ≫ i) ⁻¹ᵁ U)
        (((Scheme.Modules.pullbackCongr comm).hom.app Ω).app (((g ≫ h) ≫ i) ⁻¹ᵁ U)
          (((Scheme.Modules.pullbackComp (g ≫ h) i).hom.app Ω).app (((g ≫ h) ≫ i) ⁻¹ᵁ U)
            ((g ≫ h).pullbackSectionsLE ((PB i).obj Ω) (i ⁻¹ᵁ U) (((g ≫ h) ≫ i) ⁻¹ᵁ U) _
              (i.pullbackSectionsLE Ω U (i ⁻¹ᵁ U) le_rfl sΩ))))
      = (j ≫ f₀).pullbackSectionsLE ((PB r).obj Ω) (r ⁻¹ᵁ U) (((g ≫ h) ≫ i) ⁻¹ᵁ U) _
          (r.pullbackSectionsLE Ω U (r ⁻¹ᵁ U) le_rfl sΩ) :=
        hTZiso U sΩ (((g ≫ h) ≫ i) ⁻¹ᵁ U) _
    _ = ((Scheme.Modules.pullbackCongr
            (pullback.lift_fst (j ≫ f₀) (g ≫ h) comm.symm)).hom.app ((PB r).obj Ω)).app
          (((g ≫ h) ≫ i) ⁻¹ᵁ U)
          (((Scheme.Modules.pullbackComp (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm)
              (pullback.fst r i)).hom.app ((PB r).obj Ω)).app (((g ≫ h) ≫ i) ⁻¹ᵁ U)
            (((PB (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm)).map
              ((Scheme.Modules.pullbackComp (pullback.snd r i) i).hom.app Ω ≫
                (Scheme.Modules.pullbackCongr
                  (IsPullback.of_hasPullback r i).w.symm).hom.app Ω ≫
                (Scheme.Modules.pullbackComp (pullback.fst r i) r).inv.app Ω)).app
              (((g ≫ h) ≫ i) ⁻¹ᵁ U)
              (((Scheme.Modules.pullbackComp (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm)
                  (pullback.snd r i)).inv.app ((PB i).obj Ω)).app (((g ≫ h) ≫ i) ⁻¹ᵁ U)
                (((pullback.lift (j ≫ f₀) (g ≫ h) comm.symm) ≫
                    pullback.snd r i).pullbackSectionsLE ((PB i).obj Ω) (i ⁻¹ᵁ U)
                  (((g ≫ h) ≫ i) ⁻¹ᵁ U)
                  (by exact LE.le.trans (le_of_eq (show ((g ≫ h) ≫ i) ⁻¹ᵁ U = (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm) ⁻¹ᵁ ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ U)) by simp only [← Scheme.Hom.comp_preimage, ← Category.assoc, pullback.lift_snd])) (Set.preimage_mono le_rfl))
                  (i.pullbackSectionsLE Ω U (i ⁻¹ᵁ U) le_rfl sΩ))))) := by
        rw [Scheme.Hom.pullbackSectionsLE_comp (pullback.snd r i) ((PB i).obj Ω) (i ⁻¹ᵁ U)
            (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm) ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ U)) le_rfl
            (le_of_eq (show ((g ≫ h) ≫ i) ⁻¹ᵁ U = (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm) ⁻¹ᵁ ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ U)) by simp only [← Scheme.Hom.comp_preimage, ← Category.assoc, pullback.lift_snd]))
            (i.pullbackSectionsLE Ω U (i ⁻¹ᵁ U) le_rfl sΩ), stepNat,
          ← Scheme.Modules.pullbackCompIsoOfCommSq_hom_app
            (sq := ⟨(IsPullback.of_hasPullback r i).w.symm⟩),
          Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE,
          Scheme.Hom.pullbackSectionsLE_comp_hom,
          Scheme.Hom.pullbackSectionsLE_congr]
        exact le_of_eq (by rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
          (IsPullback.of_hasPullback r i).w])
    _ = ((Scheme.Modules.pullbackCongr
            (pullback.lift_fst (j ≫ f₀) (g ≫ h) comm.symm)).hom.app ((PB r).obj Ω)).app
          (((g ≫ h) ≫ i) ⁻¹ᵁ U)
          (((Scheme.Modules.pullbackComp (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm)
              (pullback.fst r i)).hom.app ((PB r).obj Ω)).app (((g ≫ h) ≫ i) ⁻¹ᵁ U)
            (((PB (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm)).map
              ((Scheme.Modules.pullbackComp (pullback.snd r i) i).hom.app Ω ≫
                (Scheme.Modules.pullbackCongr
                  (IsPullback.of_hasPullback r i).w.symm).hom.app Ω ≫
                (Scheme.Modules.pullbackComp (pullback.fst r i) r).inv.app Ω)).app
              (((g ≫ h) ≫ i) ⁻¹ᵁ U)
              (((Scheme.Modules.pullbackComp (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm)
                  (pullback.snd r i)).inv.app ((PB i).obj Ω)).app (((g ≫ h) ≫ i) ⁻¹ᵁ U)
                (((Scheme.Modules.pullbackCongr
                    (pullback.lift_snd (j ≫ f₀) (g ≫ h) comm.symm)).inv.app
                  ((PB i).obj Ω)).app (((g ≫ h) ≫ i) ⁻¹ᵁ U)
                  ((g ≫ h).pullbackSectionsLE ((PB i).obj Ω) (i ⁻¹ᵁ U)
                    (((g ≫ h) ≫ i) ⁻¹ᵁ U) le_rfl
                    (i.pullbackSectionsLE Ω U (i ⁻¹ᵁ U) le_rfl sΩ)))))) := by
        congr 1
        congr 1
        congr 1
        congr 1
        exact (pullbackCongr_inv_app_pullbackSectionsLE
          (pullback.lift_snd (j ≫ f₀) (g ≫ h) comm.symm) ((PB i).obj Ω) (i ⁻¹ᵁ U)
          (((g ≫ h) ≫ i) ⁻¹ᵁ U) le_rfl
          (by exact LE.le.trans (le_of_eq (show ((g ≫ h) ≫ i) ⁻¹ᵁ U = (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm) ⁻¹ᵁ ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ U)) by simp only [← Scheme.Hom.comp_preimage, ← Category.assoc, pullback.lift_snd])) (Set.preimage_mono le_rfl))
          (i.pullbackSectionsLE Ω U (i ⁻¹ᵁ U) le_rfl sΩ)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Per-chart section identity for the geometric relative ambient difference: on an affine
chart, the geometric difference sends the pulled-back differential of an ideal section to
the difference of its two pullbacks, as an ideal section. -/
theorem relativeAmbientDifferenceGeometricChainLeft_chartSection
    {R : CommRingCat.{u}} {W W' Z P P' U U' : Scheme.{u}} [IsAffine W] [IsAffine W']
    (σ : W ⟶ Spec R) [hW : W.Over (Spec R)]
    {i : U ⟶ P} [IsClosedImmersion i] {i' : U' ⟶ P'} [IsClosedImmersion i']
    {h : U' ⟶ U} {Ω : P.Modules}
    (d : i.conormal.obj ⟶ (PB i).obj Ω)
    {r : W ⟶ P} {r' : W' ⟶ P'} {j : Z ⟶ W'} {g : Z ⟶ U'} [IsClosedImmersion j]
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
    (V : P.Opens) (φ : Γ(i.ker.sheaf, V)) (O : Z.Opens)
    (hO : O ≤ (g ≫ h) ⁻¹ᵁ (i ⁻¹ᵁ V))
    (hO' : O ≤ j ⁻¹ᵁ (pullback.lift f₀ f₁ hs ⁻¹ᵁ
      ((pullback.snd σ σ ⁻¹ᵁ (r ⁻¹ᵁ V)) ⊓ (pullback.fst σ σ ⁻¹ᵁ (r ⁻¹ᵁ V))))) :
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
      (((PB g).map ((PB h).map d) ≫ (PB g).map Δ) ≫ conormalCartesianMap cart).app O
        (g.pullbackSectionsLE ((PB h).obj i.conormal.obj)
          (h ⁻¹ᵁ (i ⁻¹ᵁ V)) O
          (by simpa [AlgebraicGeometry.Scheme.Hom.comp_preimage] using hO)
          (h.pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ V)
            (h ⁻¹ᵁ (i ⁻¹ᵁ V)) le_rfl
            (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv _
              (i.pullbackSections i.ker.sheaf V φ)))) =
        Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv O
          (j.pullbackSectionsLE j.ker.sheaf _ O hO' zz) := by
  set a : Γ(W, r ⁻¹ᵁ V) :=
    r.appLE V (r ⁻¹ᵁ V) le_rfl (Scheme.Modules.Hom.app i.ker.sheafι V φ) with hadef
  set t' : Γ((PB r).obj Ω, r ⁻¹ᵁ V) :=
    Scheme.Modules.Hom.app chartIsoAt.inv (r ⁻¹ᵁ V) ((W.universalDerivation R).d a) with ht'def
  obtain ⟨x0, hx0ι, hx0sec⟩ := conormalCartesianMap_app_pullbackSectionsLE_cart
    (IsPullback.of_hasPullback r i) V φ
  have hs0eq : Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
        (i.pullbackSections i.ker.sheaf V φ) =
      Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
        (i.pullbackSectionsLE i.ker.sheaf V (i ⁻¹ᵁ V) le_rfl φ) := by
    rw [Scheme.Hom.pullbackSectionsLE_self]
  have hKU0 : (pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V) ≤ (pullback.fst r i) ⁻¹ᵁ (r ⁻¹ᵁ V) :=
    le_of_eq (by rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
      (IsPullback.of_hasPullback r i).w])
  have hordU0 : Scheme.Modules.Hom.app
        (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := R)
          (pullback.fst r i))).choose
        ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V))
        (Scheme.Modules.Hom.app (pullback.fst r i).conormalObjIsoPullbackKer.inv
          ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V))
          ((pullback.fst r i).pullbackSectionsLE (pullback.fst r i).ker.sheaf (r ⁻¹ᵁ V)
            ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) hKU0 x0)) =
      (pullback.fst r i).pullbackSectionsLE (W.relativeDifferentials R) (r ⁻¹ᵁ V)
        ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) hKU0 ((W.universalDerivation R).d a) := by
    have hspec := ordinaryConormalDifferential_app_pullbackSections (R := R)
      (pullback.fst r i) (r ⁻¹ᵁ V) x0
    rw [hx0ι] at hspec
    have h1 : Scheme.Modules.Hom.app (pullback.fst r i).conormalObjIsoPullbackKer.inv
          ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V))
          ((pullback.fst r i).pullbackSectionsLE (pullback.fst r i).ker.sheaf (r ⁻¹ᵁ V)
            ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) hKU0 x0) =
        ((pullback.fst r i).conormal.obj).val.map (homOfLE hKU0).op
          (Scheme.Modules.Hom.app (pullback.fst r i).conormalObjIsoPullbackKer.inv
            ((pullback.fst r i) ⁻¹ᵁ (r ⁻¹ᵁ V))
            ((pullback.fst r i).pullbackSections (pullback.fst r i).ker.sheaf (r ⁻¹ᵁ V) x0)) := by
      rw [Scheme.Hom.pullbackSectionsLE_apply]
      exact PresheafOfModules.naturality_apply _ _ _
    have h2 : ∀ y : Γ((pullback.fst r i).conormal.obj, (pullback.fst r i) ⁻¹ᵁ (r ⁻¹ᵁ V)),
        Scheme.Modules.Hom.app
          (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := R)
            (pullback.fst r i))).choose
          ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V))
          (((pullback.fst r i).conormal.obj).val.map (homOfLE hKU0).op y) =
        ((PB (pullback.fst r i)).obj (W.relativeDifferentials R)).val.map
          (homOfLE hKU0).op
          (Scheme.Modules.Hom.app
            (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := R)
              (pullback.fst r i))).choose
            ((pullback.fst r i) ⁻¹ᵁ (r ⁻¹ᵁ V)) y) := by
      intro y
      exact PresheafOfModules.naturality_apply _ _ _
    erw [h1, h2, hspec, ← Scheme.Hom.pullbackSectionsLE_apply]
  have hinj : ∀ x y : Γ((PB (pullback.fst r i)).obj ((PB r).obj Ω),
        ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V))),
      Scheme.Modules.Hom.app ((PB (pullback.fst r i)).map chartIsoAt.hom)
          ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) x =
        Scheme.Modules.Hom.app ((PB (pullback.fst r i)).map chartIsoAt.hom)
          ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) y → x = y := by
    intro x y hxy
    have hinv : ∀ z : Γ((PB (pullback.fst r i)).obj ((PB r).obj Ω),
          ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V))),
        Scheme.Modules.Hom.app ((PB (pullback.fst r i)).map chartIsoAt.inv)
            ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V))
            (Scheme.Modules.Hom.app ((PB (pullback.fst r i)).map chartIsoAt.hom)
              ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) z) = z := by
      intro z
      have h := congrArg (fun φ => Scheme.Modules.Hom.app φ
        ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) z)
        (Iso.hom_inv_id ((PB (pullback.fst r i)).mapIso chartIsoAt))
      rw [Scheme.Modules.Hom.comp_app] at h
      simpa only [CategoryTheory.ConcreteCategory.comp_apply, Functor.mapIso_hom,
        Functor.mapIso_inv, Scheme.Modules.Hom.id_app,
        CategoryTheory.ConcreteCategory.id_apply] using h
    rw [← hinv x, ← hinv y, hxy]
  have hhomt' : Scheme.Modules.Hom.app chartIsoAt.hom (r ⁻¹ᵁ V) t' =
      (W.universalDerivation R).d a := by
    rw [ht'def]
    have h := congrArg (fun φ => Scheme.Modules.Hom.app φ (r ⁻¹ᵁ V)
      ((W.universalDerivation R).d a)) (Iso.inv_hom_id chartIsoAt)
    rw [Scheme.Modules.Hom.comp_app] at h
    simpa only [CategoryTheory.ConcreteCategory.comp_apply, Scheme.Modules.Hom.id_app,
      CategoryTheory.ConcreteCategory.id_apply] using h
  have stepR : Scheme.Modules.Hom.app ((PB (pullback.fst r i)).map chartIsoAt.hom)
        ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V))
        ((pullback.fst r i).pullbackSectionsLE ((PB r).obj Ω) (r ⁻¹ᵁ V)
          ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) hKU0 t') =
      (pullback.fst r i).pullbackSectionsLE (W.relativeDifferentials R) (r ⁻¹ᵁ V)
        ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) hKU0 ((W.universalDerivation R).d a) := by
    rw [Scheme.Hom.pullbackSectionsLE_naturality, hhomt']
  have stepL : Scheme.Modules.Hom.app ((PB (pullback.fst r i)).map chartIsoAt.hom)
        ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V))
        (((Scheme.Modules.pullbackComp (pullback.snd r i) i).hom.app Ω ≫
          (Scheme.Modules.pullbackCongr (IsPullback.of_hasPullback r i).w.symm).hom.app Ω ≫
          (Scheme.Modules.pullbackComp (pullback.fst r i) r).inv.app Ω).app
          ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V))
          ((pullback.snd r i).pullbackSectionsLE ((PB i).obj Ω) (i ⁻¹ᵁ V)
            ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) le_rfl
            (Scheme.Modules.Hom.app d (i ⁻¹ᵁ V)
              (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
                (i.pullbackSections i.ker.sheaf V φ))))) =
      (pullback.fst r i).pullbackSectionsLE (W.relativeDifferentials R) (r ⁻¹ᵁ V)
        ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) hKU0 ((W.universalDerivation R).d a) := by
    erw [← Scheme.Hom.pullbackSectionsLE_naturality]
    calc Scheme.Modules.Hom.app ((PB (pullback.fst r i)).map chartIsoAt.hom)
          ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V))
          (((Scheme.Modules.pullbackComp (pullback.snd r i) i).hom.app Ω ≫
            (Scheme.Modules.pullbackCongr (IsPullback.of_hasPullback r i).w.symm).hom.app Ω ≫
            (Scheme.Modules.pullbackComp (pullback.fst r i) r).inv.app Ω).app
            ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V))
            (((PB (pullback.snd r i)).map d).app ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V))
              ((pullback.snd r i).pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ V)
                ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) le_rfl
                (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
                  (i.pullbackSections i.ker.sheaf V φ)))))
        = (((PB (pullback.snd r i)).map d ≫
            (Scheme.Modules.pullbackComp (pullback.snd r i) i).hom.app Ω ≫
            (Scheme.Modules.pullbackCongr (IsPullback.of_hasPullback r i).w.symm).hom.app Ω ≫
            (Scheme.Modules.pullbackComp (pullback.fst r i) r).inv.app Ω ≫
            (PB (pullback.fst r i)).map chartIsoAt.hom).app
            ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V))
            ((pullback.snd r i).pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ V)
              ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) le_rfl
              (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
                (i.pullbackSections i.ker.sheaf V φ)))) := by
          simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.ConcreteCategory.comp_apply]
          try rfl
      _ = ((conormalCartesianMap (IsPullback.of_hasPullback r i) ≫
            (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := R)
              (pullback.fst r i))).choose).app
            ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V))
            ((pullback.snd r i).pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ V)
              ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) le_rfl
              (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
                (i.pullbackSections i.ker.sheaf V φ)))) := by
          rw [hcomp]
      _ = Scheme.Modules.Hom.app
            (ExistsUnique.exists (existsOrdinaryConormalDifferential (R := R)
              (pullback.fst r i))).choose
            ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V))
            ((conormalCartesianMap (IsPullback.of_hasPullback r i)).app
              ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V))
              ((pullback.snd r i).pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ V)
                ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) le_rfl
                (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
                  (i.pullbackSections i.ker.sheaf V φ)))) := by
          simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.ConcreteCategory.comp_apply]
          try rfl
      _ = (pullback.fst r i).pullbackSectionsLE (W.relativeDifferentials R) (r ⁻¹ᵁ V)
            ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) hKU0 ((W.universalDerivation R).d a) := by
          rw [hs0eq, hx0sec _ le_rfl hKU0]
          exact hordU0
  have hK : ((Scheme.Modules.pullbackComp (pullback.snd r i) i).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr (IsPullback.of_hasPullback r i).w.symm).hom.app Ω ≫
        (Scheme.Modules.pullbackComp (pullback.fst r i) r).inv.app Ω).app
        ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V))
        ((pullback.snd r i).pullbackSectionsLE ((PB i).obj Ω) (i ⁻¹ᵁ V)
          ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) le_rfl
          (Scheme.Modules.Hom.app d (i ⁻¹ᵁ V)
            (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
              (i.pullbackSections i.ker.sheaf V φ)))) =
      (pullback.fst r i).pullbackSectionsLE ((PB r).obj Ω) (r ⁻¹ᵁ V)
        ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) hKU0 t' := by
    apply hinj
    rw [stepL, stepR]
  have hOloc : O ≤ j ⁻¹ᵁ (f₀ ⁻¹ᵁ (r ⁻¹ᵁ V)) := by
    have e : j ⁻¹ᵁ (f₀ ⁻¹ᵁ (r ⁻¹ᵁ V)) = (g ≫ h) ⁻¹ᵁ (i ⁻¹ᵁ V) := by
      simp only [← Scheme.Hom.comp_preimage, comm, Category.assoc]
    rw [e]
    exact hO
  obtain ⟨zz, hzzι, hzzsec⟩ := affineRelativeDiagonalDifference_app_pullbackSections_local
    σ f₀ f₁ j hs hf eDiag heDiag Δlocal sqdiag hform (r ⁻¹ᵁ V) a O hOloc hO'
  refine ⟨zz, hzzι, ?_⟩
  have stepNat2 : ((PB (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm)).map
        ((Scheme.Modules.pullbackComp (pullback.snd r i) i).hom.app Ω ≫
          (Scheme.Modules.pullbackCongr (IsPullback.of_hasPullback r i).w.symm).hom.app Ω ≫
          (Scheme.Modules.pullbackComp (pullback.fst r i) r).inv.app Ω)).app O
        ((pullback.lift (j ≫ f₀) (g ≫ h) comm.symm).pullbackSectionsLE
          ((PB (pullback.snd r i)).obj ((PB i).obj Ω)) ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) O
          (by exact le_trans hO (le_of_eq (show (g ≫ h) ⁻¹ᵁ (i ⁻¹ᵁ V) = (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm) ⁻¹ᵁ ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) by simp only [← Scheme.Hom.comp_preimage, ← Category.assoc, pullback.lift_snd])))
          ((pullback.snd r i).pullbackSectionsLE ((PB i).obj Ω) (i ⁻¹ᵁ V)
            ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) le_rfl
            (Scheme.Modules.Hom.app d (i ⁻¹ᵁ V)
              (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
                (i.pullbackSections i.ker.sheaf V φ))))) =
      (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm).pullbackSectionsLE
        ((PB (pullback.fst r i)).obj ((PB r).obj Ω)) ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) O
        (by exact le_trans hO (le_of_eq (show (g ≫ h) ⁻¹ᵁ (i ⁻¹ᵁ V) = (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm) ⁻¹ᵁ ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) by simp only [← Scheme.Hom.comp_preimage, ← Category.assoc, pullback.lift_snd])))
        (((Scheme.Modules.pullbackComp (pullback.snd r i) i).hom.app Ω ≫
          (Scheme.Modules.pullbackCongr (IsPullback.of_hasPullback r i).w.symm).hom.app Ω ≫
          (Scheme.Modules.pullbackComp (pullback.fst r i) r).inv.app Ω).app
          ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V))
          ((pullback.snd r i).pullbackSectionsLE ((PB i).obj Ω) (i ⁻¹ᵁ V)
            ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) le_rfl
            (Scheme.Modules.Hom.app d (i ⁻¹ᵁ V)
              (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
                (i.pullbackSections i.ker.sheaf V φ))))) :=
    Scheme.Hom.pullbackSectionsLE_naturality _ _ _ _ _ _ _
  have hTZapp : ((Scheme.Modules.pullbackComp (j ≫ f₀) r).inv.app Ω).app O
        (((Scheme.Modules.pullbackCongr comm).hom.app Ω).app O
          (((Scheme.Modules.pullbackComp (g ≫ h) i).hom.app Ω).app O
            ((g ≫ h).pullbackSectionsLE ((PB i).obj Ω) (i ⁻¹ᵁ V) O hO
              (Scheme.Modules.Hom.app d (i ⁻¹ᵁ V)
                (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
                  (i.pullbackSections i.ker.sheaf V φ)))))) =
      (j ≫ f₀).pullbackSectionsLE ((PB r).obj Ω) (r ⁻¹ᵁ V) O
        (by exact LE.le.trans hO (le_of_eq (show (g ≫ h) ⁻¹ᵁ (i ⁻¹ᵁ V) = (j ≫ f₀) ⁻¹ᵁ (r ⁻¹ᵁ V) by simp only [← Scheme.Hom.comp_preimage, comm, Category.assoc]))) t' := by
    calc ((Scheme.Modules.pullbackComp (j ≫ f₀) r).inv.app Ω).app O
          (((Scheme.Modules.pullbackCongr comm).hom.app Ω).app O
            (((Scheme.Modules.pullbackComp (g ≫ h) i).hom.app Ω).app O
              ((g ≫ h).pullbackSectionsLE ((PB i).obj Ω) (i ⁻¹ᵁ V) O hO
                (Scheme.Modules.Hom.app d (i ⁻¹ᵁ V)
                  (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
                    (i.pullbackSections i.ker.sheaf V φ))))))
        = (((Scheme.Modules.pullbackComp (g ≫ h) i).hom.app Ω ≫
            (Scheme.Modules.pullbackCongr comm).hom.app Ω ≫
            (Scheme.Modules.pullbackComp (j ≫ f₀) r).inv.app Ω).app O
            ((g ≫ h).pullbackSectionsLE ((PB i).obj Ω) (i ⁻¹ᵁ V) O hO
              (Scheme.Modules.Hom.app d (i ⁻¹ᵁ V)
                (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
                  (i.pullbackSections i.ker.sheaf V φ))))) := by
          simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.ConcreteCategory.comp_apply]
          try rfl
      _ = (((Scheme.Modules.pullbackCongr
              (pullback.lift_snd (j ≫ f₀) (g ≫ h) comm.symm)).inv.app ((PB i).obj Ω) ≫
            (Scheme.Modules.pullbackComp (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm)
              (pullback.snd r i)).inv.app ((PB i).obj Ω) ≫
            (PB (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm)).map
              ((Scheme.Modules.pullbackComp (pullback.snd r i) i).hom.app Ω ≫
                (Scheme.Modules.pullbackCongr
                  (IsPullback.of_hasPullback r i).w.symm).hom.app Ω ≫
                (Scheme.Modules.pullbackComp (pullback.fst r i) r).inv.app Ω) ≫
            (Scheme.Modules.pullbackComp (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm)
              (pullback.fst r i)).hom.app ((PB r).obj Ω) ≫
            (Scheme.Modules.pullbackCongr
              (pullback.lift_fst (j ≫ f₀) (g ≫ h) comm.symm)).hom.app ((PB r).obj Ω)).app O
            ((g ≫ h).pullbackSectionsLE ((PB i).obj Ω) (i ⁻¹ᵁ V) O hO
              (Scheme.Modules.Hom.app d (i ⁻¹ᵁ V)
                (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
                  (i.pullbackSections i.ker.sheaf V φ))))) := by
          rw [pullbackCompTransport_commSq comm]
          try rfl
      _ = ((Scheme.Modules.pullbackCongr
              (pullback.lift_fst (j ≫ f₀) (g ≫ h) comm.symm)).hom.app ((PB r).obj Ω)).app O
            (((Scheme.Modules.pullbackComp (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm)
                (pullback.fst r i)).hom.app ((PB r).obj Ω)).app O
              (((PB (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm)).map
                ((Scheme.Modules.pullbackComp (pullback.snd r i) i).hom.app Ω ≫
                  (Scheme.Modules.pullbackCongr
                    (IsPullback.of_hasPullback r i).w.symm).hom.app Ω ≫
                  (Scheme.Modules.pullbackComp (pullback.fst r i) r).inv.app Ω)).app O
                (((Scheme.Modules.pullbackComp (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm)
                    (pullback.snd r i)).inv.app ((PB i).obj Ω)).app O
                  (((Scheme.Modules.pullbackCongr
                      (pullback.lift_snd (j ≫ f₀) (g ≫ h) comm.symm)).inv.app
                    ((PB i).obj Ω)).app O
                    ((g ≫ h).pullbackSectionsLE ((PB i).obj Ω) (i ⁻¹ᵁ V) O hO
                      (Scheme.Modules.Hom.app d (i ⁻¹ᵁ V)
                        (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
                          (i.pullbackSections i.ker.sheaf V φ)))))))) := by
          simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.ConcreteCategory.comp_apply]
          try rfl
      _ = (j ≫ f₀).pullbackSectionsLE ((PB r).obj Ω) (r ⁻¹ᵁ V) O
            (by exact LE.le.trans hO (le_of_eq (show (g ≫ h) ⁻¹ᵁ (i ⁻¹ᵁ V) = (j ≫ f₀) ⁻¹ᵁ (r ⁻¹ᵁ V) by simp only [← Scheme.Hom.comp_preimage, comm, Category.assoc]))) t' := by
          rw [pullbackCongr_inv_app_pullbackSectionsLE (pullback.lift_snd (j ≫ f₀) (g ≫ h) comm.symm)
              ((PB i).obj Ω) (i ⁻¹ᵁ V) O hO
              (by exact LE.le.trans (le_trans hO (le_of_eq (show (g ≫ h) ⁻¹ᵁ (i ⁻¹ᵁ V) = (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm) ⁻¹ᵁ ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) by simp only [← Scheme.Hom.comp_preimage, ← Category.assoc, pullback.lift_snd]))) (Set.preimage_mono le_rfl))
              (Scheme.Modules.Hom.app d (i ⁻¹ᵁ V)
                (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
                  (i.pullbackSections i.ker.sheaf V φ))),
            Scheme.Hom.pullbackSectionsLE_comp (pullback.snd r i) ((PB i).obj Ω) (i ⁻¹ᵁ V)
              (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm) ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) le_rfl
              (by exact le_trans hO (le_of_eq (show (g ≫ h) ⁻¹ᵁ (i ⁻¹ᵁ V) = (pullback.lift (j ≫ f₀) (g ≫ h) comm.symm) ⁻¹ᵁ ((pullback.snd r i) ⁻¹ᵁ (i ⁻¹ᵁ V)) by simp only [← Scheme.Hom.comp_preimage, ← Category.assoc, pullback.lift_snd])))
              (Scheme.Modules.Hom.app d (i ⁻¹ᵁ V)
                (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
                  (i.pullbackSections i.ker.sheaf V φ))),
            stepNat2, hK,
            Scheme.Hom.pullbackSectionsLE_comp_hom, Scheme.Hom.pullbackSectionsLE_congr]
  have hmain : (((PB g).map ((PB h).map d) ≫ (PB g).map Δ) ≫ conormalCartesianMap cart).app O
        (g.pullbackSectionsLE ((PB h).obj i.conormal.obj) (h ⁻¹ᵁ (i ⁻¹ᵁ V)) O
          (by simpa [AlgebraicGeometry.Scheme.Hom.comp_preimage] using hO)
          (h.pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ V) (h ⁻¹ᵁ (i ⁻¹ᵁ V)) le_rfl
            (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
              (i.pullbackSections i.ker.sheaf V φ)))) =
      Δlocal.app O (j.pullbackSectionsLE ((PB f₀).obj (W.relativeDifferentials R))
        (f₀ ⁻¹ᵁ (r ⁻¹ᵁ V)) O hOloc
        (f₀.pullbackSectionsLE (W.relativeDifferentials R) (r ⁻¹ᵁ V)
          (f₀ ⁻¹ᵁ (r ⁻¹ᵁ V)) le_rfl ((W.universalDerivation R).d a))) := by
    rw [Category.assoc, hchartΔ]
    simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.ConcreteCategory.comp_apply]
    simp only [Scheme.Hom.pullbackSectionsLE_naturality]
    have step1 : ((Scheme.Modules.pullbackComp g h).hom.app ((PB i).obj Ω)).app O
        (g.pullbackSectionsLE ((PB h).obj ((PB i).obj Ω)) (h ⁻¹ᵁ (i ⁻¹ᵁ V)) O
          (by simpa [AlgebraicGeometry.Scheme.Hom.comp_preimage] using hO)
          (h.pullbackSectionsLE ((PB i).obj Ω) (i ⁻¹ᵁ V) (h ⁻¹ᵁ (i ⁻¹ᵁ V)) le_rfl
            (Scheme.Modules.Hom.app d (i ⁻¹ᵁ V)
              (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
                (i.pullbackSections i.ker.sheaf V φ))))) =
      (g ≫ h).pullbackSectionsLE ((PB i).obj Ω) (i ⁻¹ᵁ V) O hO
        (Scheme.Modules.Hom.app d (i ⁻¹ᵁ V)
          (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
            (i.pullbackSections i.ker.sheaf V φ))) :=
      Scheme.Hom.pullbackSectionsLE_comp_hom h ((PB i).obj Ω) (i ⁻¹ᵁ V) g
        (h ⁻¹ᵁ (i ⁻¹ᵁ V)) le_rfl
        (by simpa [AlgebraicGeometry.Scheme.Hom.comp_preimage] using hO)
        (Scheme.Modules.Hom.app d (i ⁻¹ᵁ V)
          (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
            (i.pullbackSections i.ker.sheaf V φ)))
    have nat1 : ((PB j).map ((PB f₀).map chartIsoAt.hom)).app O
        (j.pullbackSectionsLE ((PB f₀).obj ((PB r).obj Ω)) (f₀ ⁻¹ᵁ (r ⁻¹ᵁ V)) O hOloc
          (f₀.pullbackSectionsLE ((PB r).obj Ω) (r ⁻¹ᵁ V) (f₀ ⁻¹ᵁ (r ⁻¹ᵁ V)) le_rfl t')) =
      j.pullbackSectionsLE ((PB f₀).obj (W.relativeDifferentials R)) (f₀ ⁻¹ᵁ (r ⁻¹ᵁ V)) O hOloc
        (((PB f₀).map chartIsoAt.hom).app (f₀ ⁻¹ᵁ (r ⁻¹ᵁ V))
          (f₀.pullbackSectionsLE ((PB r).obj Ω) (r ⁻¹ᵁ V) (f₀ ⁻¹ᵁ (r ⁻¹ᵁ V)) le_rfl t')) :=
      Scheme.Hom.pullbackSectionsLE_naturality _ _ _ _ _ _ _
    have nat2 : ((PB f₀).map chartIsoAt.hom).app (f₀ ⁻¹ᵁ (r ⁻¹ᵁ V))
        (f₀.pullbackSectionsLE ((PB r).obj Ω) (r ⁻¹ᵁ V) (f₀ ⁻¹ᵁ (r ⁻¹ᵁ V)) le_rfl t') =
      f₀.pullbackSectionsLE (W.relativeDifferentials R) (r ⁻¹ᵁ V) (f₀ ⁻¹ᵁ (r ⁻¹ᵁ V)) le_rfl
        (Scheme.Modules.Hom.app chartIsoAt.hom (r ⁻¹ᵁ V) t') :=
      Scheme.Hom.pullbackSectionsLE_naturality _ _ _ _ _ _ _
    calc Δlocal.app O
          (((PB j).map ((PB f₀).map chartIsoAt.hom)).app O
            (((Scheme.Modules.pullbackComp j f₀).inv.app ((PB r).obj Ω)).app O
              (((Scheme.Modules.pullbackComp (j ≫ f₀) r).inv.app Ω).app O
                (((Scheme.Modules.pullbackCongr comm).hom.app Ω).app O
                  (((Scheme.Modules.pullbackComp (g ≫ h) i).hom.app Ω).app O
                    (((Scheme.Modules.pullbackComp g h).hom.app ((PB i).obj Ω)).app O
                      (g.pullbackSectionsLE ((PB h).obj ((PB i).obj Ω)) (h ⁻¹ᵁ (i ⁻¹ᵁ V)) O
                        (by simpa [AlgebraicGeometry.Scheme.Hom.comp_preimage] using hO)
                        (h.pullbackSectionsLE ((PB i).obj Ω) (i ⁻¹ᵁ V) (h ⁻¹ᵁ (i ⁻¹ᵁ V)) le_rfl
                          (Scheme.Modules.Hom.app d (i ⁻¹ᵁ V)
                            (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
                              (i.pullbackSections i.ker.sheaf V φ)))))))))))
        = Δlocal.app O
            (((PB j).map ((PB f₀).map chartIsoAt.hom)).app O
              (((Scheme.Modules.pullbackComp j f₀).inv.app ((PB r).obj Ω)).app O
                ((j ≫ f₀).pullbackSectionsLE ((PB r).obj Ω) (r ⁻¹ᵁ V) O
                  (by exact LE.le.trans hO (le_of_eq (show (g ≫ h) ⁻¹ᵁ (i ⁻¹ᵁ V) = (j ≫ f₀) ⁻¹ᵁ (r ⁻¹ᵁ V) by simp only [← Scheme.Hom.comp_preimage, comm, Category.assoc]))) t'))) := by
          congr 1
          congr 1
          congr 1
          rw [step1]
          exact hTZapp
      _ = Δlocal.app O
            (((PB j).map ((PB f₀).map chartIsoAt.hom)).app O
              (j.pullbackSectionsLE ((PB f₀).obj ((PB r).obj Ω)) (f₀ ⁻¹ᵁ (r ⁻¹ᵁ V)) O hOloc
                (f₀.pullbackSectionsLE ((PB r).obj Ω) (r ⁻¹ᵁ V) (f₀ ⁻¹ᵁ (r ⁻¹ᵁ V)) le_rfl t'))) := by
          congr 1
          congr 1
          rw [Scheme.Hom.pullbackSectionsLE_comp f₀ ((PB r).obj Ω) (r ⁻¹ᵁ V) j
            (f₀ ⁻¹ᵁ (r ⁻¹ᵁ V)) le_rfl hOloc t']
          try rfl
      _ = Δlocal.app O (j.pullbackSectionsLE ((PB f₀).obj (W.relativeDifferentials R))
            (f₀ ⁻¹ᵁ (r ⁻¹ᵁ V)) O hOloc
            (f₀.pullbackSectionsLE (W.relativeDifferentials R) (r ⁻¹ᵁ V)
              (f₀ ⁻¹ᵁ (r ⁻¹ᵁ V)) le_rfl ((W.universalDerivation R).d a))) := by
          rw [nat1, nat2, hhomt']
  rw [hmain, hzzsec]

end HodgeAtoms.Stack
