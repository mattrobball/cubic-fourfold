module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_cohomological_bound_homology
import StacksFrontier.CategoryTheory.Abelian.SerreClass.AdjunctionEssentialImage
import StacksFrontier.AlgebraicGeometry.DerivedQCoh.CoheratorEquivalence

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite
open scoped ZeroObject
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "ℂₛ" => Spec (CommRingCat.of ℂ)
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

-- One form for these instances, the one that the public statement of `twoTermIndexComplex` uses.
attribute [-instance] CategoryTheory.catToReflQuiver
attribute [-instance] Stacks.CategoryTheory.Abelian.abelianRegular
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

attribute [local instance] HasDerivedCategory.standard _root_.Child1

universe u

/-- The pushforward `π_*` of a short exact sequence of étale modules on the family `C` whose
first term is the pullback of a finite locally free globally generated module on `Y` is short
exact on `M`. The first derived homology of the pullback of a finite locally free globally
generated module vanishes (`isZero_homology_pushforward_splitResolution`), and this class of
short exact sequences is preserved by any right exact up to degree one functor
(`Stacks.CategoryTheory.Functor.shortExact_map_of_isZero_rightDerived_one`). -/
theorem pushforward_shortExact_of_finiteLocallyFree_firstTerm
    {C M : StackOver ℂₛ} {Y : Over ℂₛ}
    (π : StackOver.Hom C M) (f : StackInGroupoids.Hom C.X (schemeStack Y.left))
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (hProper : IsProperStack π.left)
    (hFlatFP : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) π.left)
    (hFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X),
      ∃ (R : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf)))
    (E : ModEt[schemeStack Y.left])
    (hE : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.left]) E)
    (gen : E.GeneratingSections) (hgen : gen.IsFiniteType)
    (T : ShortComplex (ModEt[C.X])) (hT : T.ShortExact)
    (i : T.X₁ ≅ (Sheaf.modulePullback (RingEt[schemeStack Y.left]) (RingEt[C.X])
      (inducedEtaleRingedToposMorphism f (schemeStack_isDeligneMumford Y.left) hC)).obj E) :
    let πEt := inducedEtaleRingedToposMorphism π.left hM hC
    let push := Sheaf.moduleDirectImage πEt
    ∃ (u : push.obj T.X₁ ⟶ push.obj T.X₂) (v : push.obj T.X₂ ⟶ push.obj T.X₃) (w : u ≫ v = 0),
      (ShortComplex.mk u v w).ShortExact := by
  let hY := schemeStack_isDeligneMumford Y.left
  let πEt := inducedEtaleRingedToposMorphism π.left hM hC
  let fEt := inducedEtaleRingedToposMorphism f hY hC
  let pull := Sheaf.modulePullback (RingEt[schemeStack Y.left]) (RingEt[C.X]) fEt
  let push := Sheaf.moduleDirectImage πEt
  have hPullPi : (Sheaf.modulePullback (RingEt[M.X]) (RingEt[C.X]) πEt).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (RingEt[M.X]) (RingEt[C.X]) πEt).choose
  haveI := hPullPi
  have hPushAdd : push.Additive :=
    (Sheaf.modulePullbackDirectImageAdjunction (RingEt[M.X]) (RingEt[C.X]) πEt).right_adjoint_additive
  haveI hPushLimSize : PreservesLimitsOfSize.{0, 0} push :=
    (Sheaf.modulePullbackDirectImageAdjunction (RingEt[M.X]) (RingEt[C.X]) πEt).rightAdjoint_preservesLimits.{0, 0}
  have hPushLim : PreservesFiniteLimits push := PreservesLimitsOfSize0.preservesFiniteLimits push
  haveI := hPushAdd
  haveI := hPushLim
  have hH₁ :=
    isZero_homology_pushforward_splitResolution π f hC hM hProper hFlatFP hFibre
      (ShortComplex.mk (𝟙 E) (0 : E ⟶ E) (by simp)) hE gen hgen
  obtain ⟨iH⟩ := homologyUnboundedTotalDirectImageSingle πEt (pull.obj E) 1
  have h0 : IsZero ((push.rightDerived 1).obj (pull.obj E)) :=
    (Iso.isZero_iff iH).mp hH₁
  have h1 : IsZero ((push.rightDerived 1).obj T.X₁) :=
    h0.of_iso ((push.rightDerived 1).mapIso i)
  have hS : (T.map push).ShortExact :=
    Stacks.CategoryTheory.Functor.shortExact_map_of_isZero_rightDerived_one push hT h1
  refine ⟨push.map T.f, push.map T.g, ?_, hS⟩
  rw [← push.map_comp, T.zero, push.map_zero]

end HodgeAtoms.Stack
