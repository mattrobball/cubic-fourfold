module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.realization_restrict
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.conormalSheaf_isQuasicoherent
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.etale_module_realization
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.etale_module_realization_finite_type
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.structure_ring_sheaf_public.chartRealizationStructureRingPresheaf_isSheaf
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.fibre_products
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.scheme_object_site_locally_small
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.structure_ring_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.smoothEtaleCotangentComparisonEtaleRealizationLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.smoothEtaleCotangentComparisonEtaleRealizationRestrictionOfCover
public import TauCeti.AlgebraicGeometry.NormalCone.Regular.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.OpenSections
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreePowerFree
public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.ProjectiveSections
public import StacksFrontier.AlgebraicGeometry.ProjTwistMono.Trivialized
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.conormal_module_realization_ring_equiv

/-!
# Étale realization over an empty chart

If the stored chart scheme of an object of the scheme-chart étale site is empty, then the
ring of functions on it is trivial, every sheaf of modules over it is zero, and hence the
étale realization over the chart admits generating sections on an index type equivalent
to `Fin d` for every `d`.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans AlgebraicGeometry

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- Over an empty chart scheme, the étale realization admits generating sections whose
evaluation morphism is an isomorphism and whose index type is equivalent to `Fin d`. -/
noncomputable def etaleModuleRealization_over_empty_generatingSections
    (X : AlgSpace.{u}) (Z : Scheme.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (N : Z.Modules) (hN : N.IsQuasicoherent) {d : ℕ}
    (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (hTe : IsEmpty ↥T.U) :
    { σ : ((etaleModuleRealization X Z g N hN).over T).GeneratingSections //
      IsIso σ.π ∧ Nonempty (σ.I ≃ Fin d) } := by
  classical
  let S := (ofAlgSpace X).toSchPseudofunctor
  let Sitec := InducedCategory (AlgebraicSpaceEtaleObject S)
    (fun A : SchemeChartEtaleObjectData S => A.object)
  let Jc := schemeObjectSite S
  let E := etaleModuleRealization X Z g N hN
  haveI : HasPullbacks Sitec := schemeObjectSite_hasPullbacks X
  let P : Sitecᵒᵖ ⥤ CommRingCat.{u + 1} := chartRealizationStructureRingPresheaf S
  let P₀ : Sitecᵒᵖ ⥤ RingCat.{u + 1} := P ⋙ forget₂ CommRingCat RingCat
  have hP₀sheaf : Presheaf.IsSheaf Jc P₀ := chartRealizationStructureRingPresheaf_isSheaf X
  let Rsh : Sheaf Jc RingCat.{u + 1} := ⟨P₀, hP₀sheaf⟩
  have hSub : ∀ W : (Over T)ᵒᵖ, Subsingleton ((Rsh.over T).obj.obj W) := by
    rintro ⟨B⟩
    have hmap : AlgSpace.ofScheme.obj B.left.U ⟶ AlgSpace.ofScheme.obj T.U :=
      B.left.chart.inv ≫ B.hom.hom.φ ≫ T.chart.hom
    haveI : IsEmpty ↥B.left.U :=
      Function.isEmpty ⇑(AlgSpace.ofScheme.preimage hmap)
    have hTop : (⊤ : B.left.U.Opens) = ⊥ := by
      refine TopologicalSpace.Opens.ext ?_
      ext x
      exact ⟨fun _ => (IsEmpty.false x).elim, fun h => h.elim⟩
    haveI : Subsingleton Γ(B.left.U, ⊤) := by
      rw [hTop]
      infer_instance
    exact Function.Injective.subsingleton
      (EquivLike.injective
        (chartRealizationStructureRingPresheaf_equiv_globalSections X B.left))
  have hZfree := TauCeti.SheafOfModules.isZero_of_forall_subsingleton hSub
    (SheafOfModules.free (R := Rsh.over T) (ULift.{u + 1} (Fin d)))
  have hZE := TauCeti.SheafOfModules.isZero_of_forall_subsingleton hSub (E.over T)
  let e := IsZero.iso hZfree hZE
  let σ : (E.over T).GeneratingSections :=
    (SheafOfModules.free.generatingSections (R := Rsh.over T)
      (ULift.{u + 1} (Fin d))).equivOfIso e
  refine ⟨σ, ?_, ?_⟩
  · have hπeq : σ.π = e.hom := by
      dsimp [σ]
      rw [SheafOfModules.GeneratingSections.equivOfIso_apply_π,
        SheafOfModules.free.generatingSections_π]
      exact Category.id_comp _
    exact hπeq ▸ e.isIso_hom
  · have hI : σ.I = ULift.{u + 1} (Fin d) := by
      dsimp [σ]
      exact (SheafOfModules.GeneratingSections.equivOfIso_apply_I e _).trans
        (SheafOfModules.free.generatingSections_I (R := Rsh.over T)
          (ULift.{u + 1} (Fin d)))
    rw [hI]
    exact ⟨Equiv.ulift⟩

end HodgeAtoms.Stack
