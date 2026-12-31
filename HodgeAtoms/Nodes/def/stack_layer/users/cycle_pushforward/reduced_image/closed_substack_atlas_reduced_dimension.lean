module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import Mathlib.AlgebraicGeometry.Properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_atlas_reduced_dimension.etale_atlas_common_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_atlas_reduced_dimension.reduced_ideal_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_atlas_reduced_dimension.closed_substack_of_ideal_family
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The reduced induced closed substack on a closed irreducible `T` exists and has an étale surjective
scheme atlas, every étale surjective scheme atlas is reduced, and all have one Krull dimension. -/
@[blueprint "reduced_image.closed_substack_atlas_reduced_dimension"]
theorem closedSubstack_atlas_reduced_dimension {B : Scheme.{u}} (Y : StackOver B)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (T : Set (dmFiniteTypeProperStacks.points Y.X))
    (hTclosed : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology Y.X) T)
    (hTirr : @IsIrreducible _ (dmFiniteTypeProperStacks.pointsTopology Y.X) T) :
    ∃ W : ClosedSubstack Y.X,
      (∀ a : StackFieldPoint Y.X.toSchPseudofunctor,
        W.objects.prop ⟨op a.S⟩ a.x ↔
          (show dmFiniteTypeProperStacks.points Y.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ T) ∧
      (∃ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) W.toStack),
        IsRepresentableWith (HoldsViaSome @Etale) p ∧
          IsRepresentableWith (HoldsViaSome @Surjective) p) ∧
      (∀ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) W.toStack),
        IsRepresentableWith (HoldsViaSome @Etale) p →
          IsRepresentableWith (HoldsViaSome @Surjective) p →
            IsReduced U) ∧
      ∃ d : WithBot ℕ∞, ∀ (U : Scheme.{u})
        (p : StackInGroupoids.Hom (schemeStack U) W.toStack),
        IsRepresentableWith (HoldsViaSome @Etale) p →
          IsRepresentableWith (HoldsViaSome @Surjective) p →
            topologicalKrullDim U = d := by
  classical
  have etale_surj_isReduced_iff : ∀ {U₁ U₂ : Scheme.{u}} (f : U₁ ⟶ U₂) [Etale f] [Surjective f],
      IsReduced U₁ ↔ IsReduced U₂ := by
    intro U₁ U₂ f _ hfS
    constructor
    · intro _
      have : ∀ y : U₂, _root_.IsReduced (U₂.presheaf.stalk y) := fun y => by
        obtain ⟨x, rfl⟩ := hfS.surj y
        have := isReduced_stalk_of_isReduced U₁ x
        exact f.isReduced_stalk_of_flat x
      exact isReduced_of_isReduced_stalk U₂
    · intro _
      exact f.isReduced_of_smooth
  have etale_surj_krullDim_eq : ∀ {U₁ U₂ : Scheme.{u}} (f : U₁ ⟶ U₂) [Etale f] [Surjective f],
      topologicalKrullDim U₁ = topologicalKrullDim U₂ := by
    intro U₁ U₂ f _ _
    exact f.topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite
  have hclosed : ∃ (W : ClosedSubstack Y.X) (Z : Scheme.{u})
      (q : StackInGroupoids.Hom (schemeStack Z) W.toStack),
      (∀ a : StackFieldPoint Y.X.toSchPseudofunctor,
        W.objects.prop ⟨op a.S⟩ a.x ↔
          (show dmFiniteTypeProperStacks.points Y.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ T) ∧
      IsRepresentableWith (HoldsViaSome @Etale) q ∧
      IsRepresentableWith (HoldsViaSome @Surjective) q ∧ IsReduced Z := by
    obtain ⟨U₀, p₀, hp₀E, hp₀S⟩ := hY.1.exists_etale_atlas
    let f₀ : U₀ → StackPoints Y.X := StackPoints.ofScheme p₀
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
      dmFiniteTypeProperStacks.pointsTopology Y.X
    have hf₀_cont : Continuous f₀ :=
      continuous_iSup_rng (i := U₀) (continuous_iSup_rng (i := p₀) continuous_coinduced_rng)
    let S₀ : TopologicalSpace.Closeds U₀ := ⟨f₀ ⁻¹' T, hTclosed.preimage hf₀_cont⟩
    let J₀ : U₀.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal S₀
    obtain ⟨J, hJ_iso, hJ_map, hJ_p₀, hJ_field⟩ :=
      exists_reduced_descended_ideal p₀ hp₀E hp₀S T hTclosed S₀ rfl
    obtain ⟨W, hW_iff, hW_rep⟩ := closedSubstack_of_ideal_family J hJ_iso hJ_map
    let P : Y.X.toSchPseudofunctor.ObjectProperty := W.objects
    let _ : P.IsClosedUnderIsomorphisms := W.isClosedUnderIsomorphisms
    let _ : P.IsClosedUnderMapObj := W.isClosedUnderMapObj
    let hStack : P.fullsubcategory.IsStack Scheme.fppfTopology :=
      W.isStack
    have hJ₀ : J U₀ ((p₀.app ⟨op U₀⟩).toFunctor.obj ⟨⟨𝟙 U₀⟩⟩) = J₀ := by
      rw [hJ_p₀, Scheme.IdealSheafData.comap_id]
    let represents (I : U₀.IdealSheafData) : Prop :=
      ∃ (R : SpaceRep P.ι p₀) (e : R.space ≅ yoneda.obj I.subscheme),
        e.inv ≫ R.toBase = yoneda.map I.subschemeι
    have hrep₀ : represents J₀ := Eq.mp (congrArg represents hJ₀) (hW_rep U₀ p₀)
    obtain ⟨R, e, he⟩ := hrep₀
    obtain ⟨q, _, hq⟩ := fullSubstack_pullback_atlas (Z := Y) P hStack p₀ J₀.subschemeι R e he
    refine ⟨W, J₀.subscheme, q, ?_, hq _ hp₀E, hq _ hp₀S, inferInstance⟩
    intro a
    exact (hW_iff ⟨op a.S⟩ a.x).trans (hJ_field a)
  obtain ⟨W, Z, q, hW, hqE, hqS, hZ⟩ := hclosed
  have commonCover (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) W.toStack)
      (hpE : IsRepresentableWith (HoldsViaSome @Etale) p)
      (hpS : IsRepresentableWith (HoldsViaSome @Surjective) p) :
      ∃ (V : Scheme.{u}) (f : V ⟶ Z) (g : V ⟶ U),
        Etale f ∧ Surjective f ∧ Etale g ∧ Surjective g :=
    etaleAtlas_common_cover q p hqE hqS hpE hpS
  refine ⟨W, hW, ⟨Z, q, hqE, hqS⟩, ?_, topologicalKrullDim Z, ?_⟩
  · intro U p hpE hpS
    obtain ⟨V, f, g, hfE, hfS, hgE, hgS⟩ := commonCover U p hpE hpS
    exact (etale_surj_isReduced_iff g).mp ((etale_surj_isReduced_iff f).mpr hZ)
  · intro U p hpE hpS
    obtain ⟨V, f, g, hfE, hfS, hgE, hgS⟩ := commonCover U p hpE hpS
    exact (etale_surj_krullDim_eq g).symm.trans (etale_surj_krullDim_eq f)

end HodgeAtoms.Stack
