module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.isom_etale_presentation_lft
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.formally_unramified_of_etale_geometric_fibres
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.isom_chart_geometric_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.isom_group_object
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.isomToBase_etale_of_finite_geometricFibres
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point

/-!
# An algebraic stack over `ℂ` with finite geometric stabilizers is Deligne–Mumford

New-layer restatement of the old `dm_from_finite_stabilizers` (stated there for pseudofunctors on
schemes over `Spec ℂ` at universe 0). The base `Spec ℂ` is kept: the claim is false in
characteristic `p` (the classifying stack of `μ_p` has trivial stabilizer groups of field points
but is not Deligne–Mumford); the proof uses Cartier's theorem in characteristic zero. The stack is
a stack over `Spec ℂ` (`StackOver`), on all schemes of universe 0.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- An algebraic stack `𝒳` over `Spec ℂ`, locally of finite type over `ℂ`, such that every object
over `Spec K` (`K` an algebraically closed field over `ℂ`, the object lying over the given map
`Spec K ⟶ Spec ℂ`) has a finite automorphism group, is Deligne–Mumford, and its isomorphism
spaces `Isom_T(a, b) ⟶ h_T` are unramified (formally unramified and locally of finite type) on
some étale presentation. -/
@[blueprint "def.stack_layer.users.dm_realization.dm_from_finite_stabilizers"]
theorem dm_from_finite_stabilizers (𝒳 : StackOver (Spec (CommRingCat.of ℂ)))
    (hArtin : IsAlgebraicStack 𝒳.X)
    (hLocallyFiniteType : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack 𝒳)
    (hFinite : ∀ (K : Type) [Field K] [Algebra ℂ K] [IsAlgClosed K]
      (x : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩),
      𝒳.str x = Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) → Finite (Aut x)) :
    dmFiniteTypeProperStacks.IsDeligneMumfordStack 𝒳.X ∧
      (∀ (T : Scheme.{0}) (a b : StackInGroupoids.Hom (schemeStack T) 𝒳.X) (R : SpaceRep a b),
        ∃ π : EtalePresentation R.isomSpace,
          FormallyUnramified (yoneda.preimage (π.a ≫ R.isomToBase)) ∧
            LocallyOfFiniteType (yoneda.preimage (π.a ≫ R.isomToBase))) := by
  have hAutFinite : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω]
      (x : 𝒳.X.toSchPseudofunctor.obj ⟨op (Spec (.of Ω))⟩), Finite (Aut x) := by
    intro Ω _ _ x
    letI : Algebra ℂ Ω := (Spec.preimage (𝒳.str x)).hom.toAlgebra
    exact hFinite Ω x (Spec.map_preimage (𝒳.str x)).symm
  have hIsom : ∀ (T : Scheme.{0}) (a b : StackInGroupoids.Hom (schemeStack T) 𝒳.X)
      (R : SpaceRep a b),
      ∃ π : EtalePresentation R.isomSpace,
        FormallyUnramified (yoneda.preimage (π.a ≫ R.isomToBase)) ∧
          LocallyOfFiniteType (yoneda.preimage (π.a ≫ R.isomToBase)) := by
    intro T a b R
    obtain ⟨π, hg⟩ :=
      exists_etalePresentation_isomSpace_locallyOfFiniteType 𝒳.X hArtin a b R
    haveI : LocallyOfFiniteType (yoneda.preimage (π.a ≫ R.isomToBase)) := hg
    refine ⟨π, formallyUnramified_of_etale_geometricFibres _ ?_, hg⟩
    intro K _ _ s
    let c : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of K))) 𝒳.X :=
      (schemeStackMap s).vcomp a
    obtain ⟨R₀, -⟩ := ((isRepresentableWith_iff c).mp (hArtin.diagonal _ c)).2.2 _ c
    have ha : Nonempty ((a.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
        (show ULift.{1} (Discrete (Spec (CommRingCat.of K) ⟶ T)) from ⟨⟨s⟩⟩) ≅
      (c.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
        (show ULift.{1} (Discrete (Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K)))
          from ⟨⟨𝟙 _⟩⟩)) := by
      have h := schemeStackMap_app_obj_point s (b := op (Spec (CommRingCat.of K))) (𝟙 _)
      rw [Category.id_comp] at h
      exact ⟨(a.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.mapIso (eqToIso h.symm)⟩
    have hq : MorphismProperty.presheaf @Etale R₀.isomToBase := by
      haveI : CharZero K := charZero_of_injective_ringHom
        (Spec.preimage (𝒳.str ((c.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          ⟨⟨𝟙 _⟩⟩))).hom.injective
      apply isomToBase_etale_of_finite_geometricFibres hArtin R₀
      intro Ω _ _ t
      exact isomToBase_fibre_finite_of_finite_aut R₀ t (hAutFinite Ω _)
    exact etale_pullback_snd_of_isomChart_of_geometricPoint R π _
      (yoneda.map_preimage _) K s R₀ ha hq
  exact ⟨etale_atlas_of_unramified_diagonal 𝒳.X hArtin hIsom, hIsom⟩

end HodgeAtoms.Stack
