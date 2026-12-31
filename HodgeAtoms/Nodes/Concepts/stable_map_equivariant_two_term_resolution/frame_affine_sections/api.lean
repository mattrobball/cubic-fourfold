module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_coordinate_data
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.associated_local_data
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pair_basis
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_cartesian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.affine_pullback_sections.chart_sections_of_basis
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api

import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pair_basis

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pull_sections.api
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pull_sections.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_coordinate_pushout
public import HodgeAtoms.Nodes.def.stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.pullback_dual.scheme_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.chart_pullback_scalars
import Mathlib.AlgebraicGeometry.Morphisms.Affine

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

variable {X Y Z : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hZ : IsDeligneMumford Z)

set_option backward.isDefEq.respectTransparency false in
/-- Additive maps on sections of a quasi-coherent pullback over an affine chart that respect scalars agree if they agree on the sections pulled from an affine target chart along a section pair. -/
theorem framePullSectionExt
    (i : StackInGroupoids.Hom Y X) (F : DifferentialStackModules X)
    (hF : F.IsQuasicoherent) (V : FrameSchemeChart X) (W : FrameSchemeChart Y)
    (s : (sectionPairPresheaf i V.obj hX hY).obj (op W.obj))
    {Q : Type 1} [AddCommGroup Q] [Module (globalFunctions W.obj.V.obj) Q]
    (f g : ((dmModulePullback i hX hY).obj F).val.obj (op W.obj) →+ Q)
    (hf : ∀ a x, f (chartRingSection Y W.obj a • x) = a • f x)
    (hg : ∀ a x, g (chartRingSection Y W.obj a • x) = a • g x)
    (he : ∀ x, f (framePullSection hX hY i F V W s x) =
      g (framePullSection hX hY i F V W s x)) : f = g := by
  have hu := etaleSectionPullback_existsUnique i hX hY F hF V.obj
    ⟨V.U,V.aff,⟨Iso.refl _⟩⟩ W.obj ⟨W.U,W.aff,⟨Iso.refl _⟩⟩ s Q
    (fun x => f (framePullSection hX hY i F V W s x))
    (by intro x y; dsimp [framePullSection]; rw [etaleSectionPullbackPub_add,map_add])
    (by intro a x; dsimp [framePullSection]; rw [etaleSectionPullbackPub_smul,hf]; rfl)
  exact DFunLike.ext _ _ (fun x => congrFun (hu.unique (y₁ := fun z => f z)
    (y₂ := fun z => g z) ⟨map_add f,hf,fun _ => rfl⟩
    ⟨map_add g,hg,fun y => (he y).symm⟩) x)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at the identity identifies functions on the underlying space of a scheme chart with scheme functions. -/
def frameChartEvaluation (V : FrameSchemeChart X) :
    globalFunctions V.obj.V.obj ≃+* Γ(V.U, ⊤) :=
  representedGlobalSectionsEvaluation V.U

set_option backward.isDefEq.respectTransparency false in
/-- The scheme map underlying a section pair between scheme charts. -/
def framePairMap
    (i : StackInGroupoids.Hom Y X) (V : FrameSchemeChart X) (W : FrameSchemeChart Y)
    (s : (sectionPairPresheaf i V.obj hX hY).obj (op W.obj)) : W.U ⟶ V.U :=
  yoneda.preimage (X := W.U) (Y := V.U) s.1.hom

set_option backward.isDefEq.respectTransparency false in
/-- An identification of module sections on an affine target chart with the functions of an affine scheme over that chart extends across a section pair to the functions of the base changed scheme, compatibly with scalars and pulled sections. -/
theorem frameAffineSectionEquiv
    (i : StackInGroupoids.Hom Y X) (F : DifferentialStackModules X)
    (hF : F.IsQuasicoherent) (V : FrameSchemeChart X) (W : FrameSchemeChart Y)
    (s : (sectionPairPresheaf i V.obj hX hY).obj (op W.obj))
    (k : W.U ⟶ V.U) (hk : framePairMap hX hY i V W s = k)
    {A B : Scheme.{0}} [IsAffine A] (π : A ⟶ V.U) (ρ : B ⟶ W.U) (u : B ⟶ A)
    (hp : IsPullback u ρ π k)
    (E : F.val.obj (op V.obj) ≃+ Γ(A, ⊤))
    (hs : ∀ a x, E (chartRingSection X V.obj a • x) =
      π.appTop.hom (frameChartEvaluation V a) * E x) :
    ∃ e : ((dmModulePullback i hX hY).obj F).val.obj (op W.obj) ≃+ Γ(B, ⊤),
      (∀ b y, e (chartRingSection Y W.obj b • y) =
        ρ.appTop.hom (frameChartEvaluation W b) * e y) ∧
      ∀ x, e (framePullSection hX hY i F V W s x) = u.appTop.hom (E x) := by
  let rV : globalFunctions V.obj.V.obj →+*
      (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V.obj) :=
    { toFun := fun g => chartRingSection X V.obj g
      map_one' := by
        rw [chartRingSection_eq]
        exact map_one (f := _)
      map_mul' := fun a b => by
        rw [chartRingSection_eq, chartRingSection_eq, chartRingSection_eq]
        exact map_mul (f := _) a b
      map_zero' := by
        rw [chartRingSection_eq]
        exact map_zero (f := _)
      map_add' := fun a b => by
        rw [chartRingSection_eq, chartRingSection_eq, chartRingSection_eq]
        exact map_add (f := _) a b }
  let rW : globalFunctions W.obj.V.obj →+*
      (structureSheafCommRing Y.toSchPseudofunctor).obj.obj (op W.obj) :=
    { toFun := fun g => chartRingSection Y W.obj g
      map_one' := by
        rw [chartRingSection_eq]
        exact map_one (f := _)
      map_mul' := fun a b => by
        rw [chartRingSection_eq, chartRingSection_eq, chartRingSection_eq]
        exact map_mul (f := _) a b
      map_zero' := by
        rw [chartRingSection_eq]
        exact map_zero (f := _)
      map_add' := fun a b => by
        rw [chartRingSection_eq, chartRingSection_eq, chartRingSection_eq]
        exact map_add (f := _) a b }

  let θ := representedGlobalSectionsEvaluation V.U
  let θ' := representedGlobalSectionsEvaluation W.U
  let _ : Module Γ(V.U, ⊤) (F.val.obj (op V.obj)) :=
    Module.compHom _ (rV.comp θ.symm.toRingHom)
  let _ : Module Γ(W.U, ⊤) (((dmModulePullback i hX hY).obj F).val.obj (op W.obj)) :=
    Module.compHom _ (rW.comp θ'.symm.toRingHom)
  have ha (r : Γ(V.U, ⊤)) : globalFunctionsMap s.1.hom (θ.symm r) =
      θ'.symm (k.appTop.hom r) := by
    have hm : s.1.hom = yoneda.map k := by
      rw [← hk]
      exact (yoneda.map_preimage (X := W.U) (Y := V.U) s.1.hom).symm
    rw [hm]
    apply θ'.injective
    rw [RingEquiv.apply_symm_apply]
    exact (representedGlobalSectionsEvaluation_map V.U W.U k (θ.symm r)).symm.trans
      (congrArg k.appTop.hom (θ.apply_symm_apply _))
  obtain ⟨pa,ps,pu⟩ := chartPullback_extensionOfScalars i hX hY F hF V.obj
    ⟨V.U,V.aff,⟨Iso.refl _⟩⟩ W.obj ⟨W.U,W.aff,⟨Iso.refl _⟩⟩ s θ.symm θ'.symm
    k.appTop.hom ha (fun _ _ => rfl) (fun _ _ => rfl)
  let _ := V.aff
  let _ := W.aff
  obtain ⟨e,he,he'⟩ := framePushoutSectionEquiv (isPushout_appTop_of_isPullback hp).flip
    (framePullSection hX hY i F V W s) pa ps pu E (fun a x =>
      (hs (θ.symm a) x).trans (congrArg (fun t => π.appTop.hom t * E x)
        (θ.apply_symm_apply a)))
  refine ⟨e,?_,he'⟩
  intro b y
  have hb := he (θ' b) y
  change e (chartRingSection Y W.obj (θ'.symm (θ' b)) • y) = _ at hb
  rw [θ'.symm_apply_apply] at hb
  exact hb

end HodgeAtoms
