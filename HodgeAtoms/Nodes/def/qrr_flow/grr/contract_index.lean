module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.contraction
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.representative
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.index_projection
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_nonempty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.generated_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.generated_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso
public section
open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pretriangulated MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.Stack

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback


local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

variable {Y : SmoothProjectiveComplexVariety} {n p : ℕ}
  {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}

/-- A change of presentation of the universal curve over the identity
of the moduli stack preserves the generated direct image. -/
theorem qrrFlowGRRIdentityPull
    (T : StableMapUniversalCurve Y p β)
    (A : NodalSchemeChart T.proj)
    (het : IsRepresentableWith (HoldsViaSome @Etale) A.toBase)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) A.toBase)
    {P : StackInGroupoids.{0}} (hP : IsDeligneMumford P)
    {k : StackInGroupoids.Hom P T.curve}
    {t : StackInGroupoids.Hom P (stableMapDMRealization Y p β).X}
    (sq : TwoCartesianSquareAt (Y := P.toSchPseudofunctor) T.proj
      (Pseudofunctor.StrongTrans.id (stableMapDMRealization Y p β).X.toSchPseudofunctor) k t)
    (D : ModEt[schemeStack Y.scheme])
    (hD : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) D)
    (gen : ∃ s : D.GeneratingSections, s.IsFiniteType) :
    let hM := (stableMapDMRealization_dm Y p β).1
    let ev := inducedEtaleRingedToposMorphism (k.vcomp T.f) (schemeStack_isDeligneMumford Y.scheme) hP
    Nonempty (T.pushPull hM D ≅ (moduleDirectImage (inducedEtaleRingedToposMorphism t hM hP)).obj
      ((modulePullback.{1} _ _ ev).obj D)) := by
  intro hM ev
  obtain ⟨_,E,_,⟨i⟩⟩ := exists_pushPull_generated_representation T hM D hD gen
    (isFiniteLocallyFree_pushPull T hM D hD gen)
  obtain ⟨j⟩ := qrrFlowGRRGeneratedPull T A het hsurj hM hP sq (k.vcomp T.f) (Iso.refl _) D hD gen E i
  obtain ⟨u⟩ := qrrFlowGRRRepresentative hM hM
    (Pseudofunctor.StrongTrans.id (stableMapDMRealization Y p β).X.toSchPseudofunctor) E _ i
  exact ⟨((etaleModuleIdIso _ hM).app (T.pushPull hM D)).symm ≪≫ u.symm ≪≫ j⟩

/-- The homogeneous stable-map index projects across stabilization
whenever the two changed universal curves are related by a contraction
preserving evaluation with invertible derived unit on bundles. -/
theorem qrrFlowGRRContractIndex
    (U : StableMapUniversalCurve Y n β) (T : StableMapUniversalCurve Y p β)
    (A : NodalSchemeChart U.proj) (B : NodalSchemeChart T.proj)
    (ea : IsRepresentableWith (HoldsViaSome @Etale) A.toBase)
    (sa : IsRepresentableWith (HoldsViaSome @Surjective) A.toBase)
    (eb : IsRepresentableWith (HoldsViaSome @Etale) B.toBase)
    (sb : IsRepresentableWith (HoldsViaSome @Surjective) B.toBase)
    (f : StackOver.Hom (stableMapDMRealization Y p β) (stableMapDMRealization Y n β))
    (hf : IsProperMorphismDMStacks (stableMapDMRealization_dm Y p β)
      (stableMapDMRealization_dm Y n β) f)
    {P Q : StackInGroupoids.{0}} (hP : IsDeligneMumford P) (hQ : IsDeligneMumford Q)
    {l : StackInGroupoids.Hom Q U.curve} {k : StackInGroupoids.Hom P T.curve}
    {t : StackInGroupoids.Hom P (stableMapDMRealization Y p β).X}
    {q : StackInGroupoids.Hom Q (stableMapDMRealization Y p β).X}
    (sq : TwoCartesianSquareAt (Y := Q.toSchPseudofunctor) U.proj f.left l q)
    (sq' : TwoCartesianSquareAt (Y := P.toSchPseudofunctor) T.proj
      (Pseudofunctor.StrongTrans.id (stableMapDMRealization Y p β).X.toSchPseudofunctor) k t)
    (ρ : StackInGroupoids.Hom P Q)
    (base : Cell(P,(stableMapDMRealization Y p β).X; t,ρ.vcomp q))
    (top : Cell(P,schemeStack Y.scheme; k.vcomp T.f,ρ.vcomp (l.vcomp U.f)))
    (hu : ∀ (W : ModEt[Q]), SheafOfModules.isFiniteLocallyFree (Oet[Q]) W →
      IsIso ((derivedPullbackDirectImageAdjunction _ _
        (inducedEtaleRingedToposMorphism ρ hQ hP)).derivedAdj.unit.app
          ((DerivedCategory.singleFunctor _ 0).obj W)))
    (V : ModEt[schemeStack Y.scheme])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) V)
    (j : ℕ) (m : ℤ) (x : rationalChowGroup (stableMapDMRealization Y p β).X m) :
    chowProperPushforward ℂ (m - (j : ℤ)) (stableMapDMRealization_dm Y p β)
        (stableMapDMRealization_dm Y n β) f hf (stableMapIndexChernCharacter p β V hV j m x) =
      stableMapIndexChernCharacter n β V hV j m
        (chowProperPushforward ℂ m (stableMapDMRealization_dm Y p β)
          (stableMapDMRealization_dm Y n β) f hf x) := by
  obtain ⟨R⟩ := stableMapIndexResolution_nonempty U (stableMapDMRealization_dm Y n β).1 V hV
  refine qrrFlowGRRIndexProjection U T V hV R f hf ?_ j m x
  rintro D hD gen E ⟨e⟩
  let hM := (stableMapDMRealization_dm Y p β).1
  obtain ⟨i⟩ := qrrFlowGRRGeneratedPull U A ea sa hM hQ sq (l.vcomp U.f) (Iso.refl _) D hD gen E e
  obtain ⟨u⟩ := qrrFlowGRRContractPush hP hQ hM (schemeStack_isDeligneMumford Y.scheme)
    ρ t q (k.vcomp T.f) (l.vcomp U.f) base top hu D hD
  obtain ⟨v⟩ := qrrFlowGRRIdentityPull T B eb sb hP sq' D hD gen
  exact ⟨i ≪≫ u ≪≫ v.symm⟩

end HodgeAtoms.Stack
