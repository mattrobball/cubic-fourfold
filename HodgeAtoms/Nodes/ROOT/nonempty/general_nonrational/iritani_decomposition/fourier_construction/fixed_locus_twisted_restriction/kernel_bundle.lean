module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_stack_resolution_cutoff
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.flf_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_stack_finite_locally_free_of_affine_charts
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.slice_restriction_quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import StacksFrontier.AlgebraicGeometry.RestrictionExact.OverExact
import StacksFrontier.AlgebraicGeometry.Divisors.IdealSheafSections.KernelSections
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedPoint
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFreeLocal
import TauCeti.Algebra.Module.Projective.Schanuel
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CokernelFinitePresentation

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms
open Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

/-- The kernel of an epimorphism of bundles is a bundle, as seen on affine étale sections. -/
theorem bigJFixed_kernel_chart {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {B A : SheafOfModules.{1} (structureSheaf X.toSchPseudofunctor)} (p : B ⟶ A) [Epi p]
    (hB : SheafOfModules.isFiniteLocallyFree (structureSheaf X.toSchPseudofunctor) B)
    (hA : SheafOfModules.isFiniteLocallyFree (structureSheaf X.toSchPseudofunctor) A) :
    SheafOfModules.isFiniteLocallyFree (structureSheaf X.toSchPseudofunctor) (kernel p) := by
  let R := structureSheaf X.toSchPseudofunctor
  have : B.IsLocallyFree := hB.1
  have : A.IsLocallyFree := hA.1
  obtain ⟨I,U,hcov,hU⟩ := dmAffineEtale_coversTop X hX
  have hloc : ∀ i : I, ((kernel p).over (U i)).IsQuasicoherent := by
    intro i
    let V := U i
    let F := SheafOfModules.overFunctor.{1} R V
    have hc := affineSlice_kernel_qcoh X hX V (hU i) (F.map p)
      (affineSlice_qcoh_presentation X hX V (hU i) _
        (sliceRestriction_isQuasicoherent B inferInstance V))
      (affineSlice_qcoh_presentation X hX V (hU i) _
        (sliceRestriction_isQuasicoherent A inferInstance V))
    exact (SheafOfModules.QuasicoherentData.ofIsIso (PreservesKernel.iso F p).inv
      hc.nonempty_quasicoherentData.some).isQuasicoherent
  have hK := SheafOfModules.IsQuasicoherent.of_coversTop (kernel p) U hcov
  have hfin := stack_isFiniteLocallyFree_of_affine_chart_sections_finiteProjective hX
    (kernel p) hK U hU hcov (by
      intro i
      let V := U i
      let F := SheafOfModules.overFunctor.{1} R V
      let R₀ := R.obj.obj (op V)
      let f := (p.val.app (op V)).hom
      have hF : F.PreservesEpimorphisms :=
        Stacks.SheafOfModules.LocalCokernel.overFunctor_preservesEpimorphisms (R := R) V
      have : Epi (F.map p) := hF.preserves p
      have hf : Function.Surjective f := affineSlice_sections_surjective hX V (hU i) (F.map p)
        (sliceRestriction_isQuasicoherent B inferInstance V)
        (sliceRestriction_isQuasicoherent A inferInstance V)
      obtain ⟨hb,hb'⟩ := sections_finiteProjective_of_isFiniteLocallyFree hX B hB V (hU i)
      obtain ⟨ha,ha'⟩ := sections_finiteProjective_of_isFiniteLocallyFree hX A hA V (hU i)
      have hp : Module.Projective R₀ (LinearMap.ker f) := LinearMap.projective_ker_of_surjective f hf
      obtain ⟨s,hs⟩ := Module.projective_lifting_property f LinearMap.id hf
      let r := (LinearMap.id - s.comp f).codRestrict (LinearMap.ker f) (by
        intro x
        change f (x - s (f x)) = 0
        rw [map_sub, ← LinearMap.comp_apply f s, hs, LinearMap.id_apply, sub_self])
      have ht : Module.Finite R₀ (LinearMap.ker f) := Module.Finite.of_surjective r (by
        intro x
        refine ⟨x.val, Subtype.ext ?_⟩
        change x.val - s (f x.val) = x.val
        rw [LinearMap.mem_ker.mp x.property, map_zero, sub_zero])
      let e : ↥((kernel p).val.obj (op V)) ≃ₗ[R₀] ↥(ModuleCat.of R₀ (LinearMap.ker f)) :=
        linearEquivOfModuleCatIso (Stacks.SheafOfModules.kernelSectionsIso (R := R) p (op V))
      have : Module.Finite R₀ ↥(ModuleCat.of R₀ (LinearMap.ker f)) := ht
      have : Module.Projective R₀ ↥(ModuleCat.of R₀ (LinearMap.ker f)) := hp
      exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv' e.symm⟩)
  obtain ⟨q,hq,hq'⟩ := hfin.exists_isFiniteLocallyFreeData
  exact ⟨q.isLocallyFree, q.isFinitePresentation⟩

/-- The first term of a short exact sequence with finite locally free middle and
last terms is finite locally free on the small étale site of a DM stack. -/
theorem bigJFixed_kernel_bundle {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (S : ShortComplex (DifferentialStackModules X)) (hs : S.ShortExact)
    (h₂ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) S.X₂)
    (h₃ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) S.X₃) :
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) S.X₁ := by
  have : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  let γ := structureSheafComparison X
  let e := Stacks.Sheaves.RingedPoint.restrictScalarsEquivalenceOfIso γ
  have : Epi S.g := hs.epi_g
  have h := bigJFixed_kernel_chart hX (e.functor.map S.g)
    (restrictScalarsIso_isFiniteLocallyFree γ.symm S.X₂ h₂)
    (restrictScalarsIso_isFiniteLocallyFree γ.symm S.X₃ h₃)
  let a : S.X₁ ≅ kernel S.g :=
    IsLimit.conePointUniqueUpToIso hs.fIsKernel (limit.isLimit _)
  let b := e.unitIso.app S.X₁ ≪≫ e.inverse.mapIso
    (e.functor.mapIso a ≪≫ PreservesKernel.iso e.functor S.g)
  have hh := restrictScalarsIso_isFiniteLocallyFree γ _ h
  let R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
  exact ⟨(SheafOfModules.isLocallyFree R).prop_of_iso b.symm hh.1,
    (SheafOfModules.isFinitePresentation R).prop_of_iso b.symm hh.2⟩
end HodgeAtoms
