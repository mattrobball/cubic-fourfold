module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization_quasi_coherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.quasi_coherent_pullback_public.quasiCoherentPullback

/-!
# Quasi-coherent pullback on the small étale site of an algebraic space

The quasi-coherent pullback `g^* N` of a quasi-coherent `O_Z`-module `N` along a morphism
`g : X ⟶ Z` of algebraic spaces, as a sheaf of `O_X`-modules on the small étale site of `X`
with the scheme-object étale site and stored charts.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u


/-- The quasi-coherent pullback is quasi-coherent on the ringed étale site,
transported from [node:def.stack_layer.users.obstruction_theory.chart_realization_quasi_coherent]
along the point-wise isomorphisms it provides. -/
theorem quasiCoherentPullback_isQuasicoherent (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent) :
    SheafOfModules.isQuasicoherent ⟨_,
      chartRealizationStructureRingPresheaf_isSheaf X⟩ (quasiCoherentPullback X Z g N hN) := by
  obtain ⟨hR, M, eM, eM_presheaf, epts, ecompat, hM, -⟩ :=
    chartRealizationQuasicoherent X Z g N hN
  let eP : M.val ≅ (quasiCoherentPullback X Z g N hN).val :=
    { hom := { app := fun A => (eM A).hom
               naturality := by
                 intro A B f
                 ext m
                 apply ULift.ext
                 exact ecompat f m }
      inv := { app := fun A => (eM A).inv
               naturality := by
                 intro A B f
                 have keyA : ∀ y : ((quasiCoherentPullback X Z g N hN).val.obj A),
                     (eM A).hom.hom ((eM A).inv.hom y) = y :=
                   fun y => ConcreteCategory.congr_hom
                     (CategoryTheory.Iso.inv_hom_id (eM A)) y
                 have keyB : ∀ y : ((quasiCoherentPullback X Z g N hN).val.obj B),
                     (eM B).hom.hom ((eM B).inv.hom y) = y :=
                   fun y => ConcreteCategory.congr_hom
                     (CategoryTheory.Iso.inv_hom_id (eM B)) y
                 ext m
                 apply (ConcreteCategory.bijective_of_isIso (eM B).hom).injective
                 apply ULift.ext
                 have s1 : ((eM B).hom.hom ((eM B).inv.hom
                       ((quasiCoherentPullback X Z g N hN).val.map f m))).down =
                     ((quasiCoherentPullback X Z g N hN).val.map f m).down :=
                   congrArg (fun z => z.down) (keyB _)
                 have s2 : ((quasiCoherentPullback X Z g N hN).val.map f m).down =
                     (chartRealization X Z g N hN).map f m.down := rfl
                 have s3 : (chartRealization X Z g N hN).map f m.down =
                     ((eM B).hom.hom (M.val.map f ((eM A).inv.hom m))).down := by
                   rw [ecompat f ((eM A).inv.hom m)]
                   rw [keyA]
                 exact s1.trans (s2.trans s3) }
      hom_inv_id := by
        apply PresheafOfModules.hom_ext
        intro A
        exact (eM A).hom_inv_id
      inv_hom_id := by
        apply PresheafOfModules.hom_ext
        intro A
        exact (eM A).inv_hom_id }
  let e : M ≅ quasiCoherentPullback X Z g N hN :=
    { hom := ⟨eP.hom⟩
      inv := ⟨eP.inv⟩
      hom_inv_id := by
        apply SheafOfModules.hom_ext
        show eP.hom ≫ eP.inv = 𝟙 _
        exact eP.hom_inv_id
      inv_hom_id := by
        apply SheafOfModules.hom_ext
        show eP.inv ≫ eP.hom = 𝟙 _
        exact eP.inv_hom_id }
  exact (SheafOfModules.isQuasicoherent ⟨_,
    chartRealizationStructureRingPresheaf_isSheaf X⟩).prop_of_iso e hM

end HodgeAtoms.Stack
