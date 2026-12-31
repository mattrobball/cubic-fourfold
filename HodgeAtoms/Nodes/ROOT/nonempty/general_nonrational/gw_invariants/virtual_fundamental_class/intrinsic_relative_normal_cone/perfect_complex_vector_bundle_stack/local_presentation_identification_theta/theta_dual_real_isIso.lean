module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts_transition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.realization_dual

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_local_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_frame_of_trivialization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_dual_local_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_dual_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_dual_pairing

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalClosed
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
  {hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)}
  {hStk : F.IsStack (Scheme.fppfTopology.over S)}
  {site : @StackBigFlatSite S F (fun T => hF (op T))}
  {hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X}

/-- A trivialization of the pullback of a finite locally free sheaf along a morphism is a
trivialization of the pullback along any morphism identified with it. -/
theorem exists_pullback_trivialization_of_eq {X X' V : Scheme.{0}} (h : X = X')
    (g : X ⟶ V) (g' : X' ⟶ V) (hg : h ▸ g = g') (M : FiniteLocallyFreeSheaf V) (n : ℕ)
    (e : (FiniteLocallyFreeSheaf.pullback g').obj M ≅ FiniteLocallyFreeSheaf.free X' (Fin n)) :
    Nonempty ((FiniteLocallyFreeSheaf.pullback g).obj M ≅
      FiniteLocallyFreeSheaf.free X (Fin n)) := by
  subst h
  subst hg
  exact ⟨e⟩

/-- The realization of the dual is the internal hom: the canonical map from the
flat realization of the dual of a finite locally free sheaf to the internal hom
from its realization into the structure sheaf is an isomorphism.
Step of `local_presentation_identification_theta`. -/
@[blueprint "theta_dual_real_isIso"]
theorem thetaDualReal_isIso (Z : thetaCharts (F := F))
    (M : FiniteLocallyFreeSheaf (thetaV Z)) :
    IsIso (realizationDualMap F site (thetaQ.obj Z) M) := by
  classical
  obtain ⟨D⟩ := thetaDual_nonempty_frames (site := site) Z M
  let e0 := fun x => Classical.choice (exists_pullback_trivialization_of_eq (D.hdom x) _ _ (D.hc x) M
    (D.n x) (D.φ x ≪≫ FiniteLocallyFreeSheaf.pullbackFreeIso _ _))
  have hM := fun x => exists_thetaPFl_over_frame_of_trivialization (site := site) Z M (D.c x)
    (D.n x) (e0 x)
  have hD := fun x => exists_thetaPFl_over_frame_of_trivialization (site := site) Z
    (FiniteLocallyFreeSheaf.dual M) (D.c x) (D.n x) (dualTrivOfIso _ M (D.n x) (e0 x))
  choose eM heM using hM
  choose eD heD using hD
  have hcov : (((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
      site.siteTopology).over ((thetaQ (F := F)).obj Z)).CoversTop
        (fun x : ULift.{1} (thetaV Z) => Over.mk (D.c x.down)) := by
    intro Y
    refine GrothendieckTopology.superset_covering _ ?_ (D.hX Y)
    rintro Y' g ⟨x, ⟨q⟩⟩
    exact ⟨ULift.up x, ⟨q ≫ eqToHom (D.hXdef x)⟩⟩
  have hdual : realizationDualMap F site (thetaQ.obj Z) M =
      curry ((β_ ((thetaPFl (site := site) Z).obj M)
        ((thetaPFl (site := site) Z).obj (FiniteLocallyFreeSheaf.dual M))).hom ≫
          realizationEvPairing F site (thetaQ.obj Z) M) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq]
    exact realizationDualMap_ev F site (thetaQ.obj Z) M
  rw [hdual]
  refine isIso_dualMap_of_local_basis (thetaRFl (site := site) Z)
    (fun x : ULift.{1} (thetaV Z) => Over.mk (D.c x.down)) hcov
    (I := fun x => ULift.{1} (Fin (D.n x.down)))
    ((thetaPFl (site := site) Z).obj M)
    ((thetaPFl (site := site) Z).obj (FiniteLocallyFreeSheaf.dual M))
    (realizationEvPairing F site (thetaQ.obj Z) M)
    (fun x => eM x.down) (fun x => eD x.down) ?_ ?_
  · intro x k
    rw [heM x.down k, heD x.down k]
    exact (thetaTrivBasisSection_pairing (site := site) Z M (D.c x.down) (D.n x.down)
      (e0 x.down) k.down k.down).trans (if_pos rfl)
  · intro x k l hkl
    rw [heM x.down l, heD x.down k]
    exact (thetaTrivBasisSection_pairing (site := site) Z M (D.c x.down) (D.n x.down)
      (e0 x.down) k.down l.down).trans (if_neg fun h => hkl (ULift.down_injective h))

end HodgeAtoms.Stack
