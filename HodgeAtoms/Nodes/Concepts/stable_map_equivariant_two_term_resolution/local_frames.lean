module

public import TauCeti.Algebra.Coalgebra.Comodule.Preadditive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector

public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.def.stack_layer.smooth_atlas
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_representable_base
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.sheaf_tensor_free
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.associated_filtration

import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.local_pure
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.local_union
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_amplitude

open TauCeti (ComoduleCat)

public noncomputable section
open CategoryTheory.Limits CategoryTheory.MonoidalCategory

open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

open scoped ZeroObject
namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
/-- On a Deligne–Mumford stack, a comodule functor identifying the regular comodule with the atlas algebra and finite comodules with duals of structured bundles gives a pure exhaustive frame filtration if it locally agrees with colimit preserving functors of the underlying vector spaces on a jointly surjective étale scheme cover. -/
theorem affineFrameFiltrationOfLocalFrames
    {M : StackOver (Spec (CommRingCat.of ℂ))}
    (hM : IsDeligneMumford M.X) (L : DifferentialStackModules M.X → Type*)
    (p : SmoothAtlas M.X.toSchPseudofunctor)
    (K H : Type) [Field K] [AddCommGroup H] [Module K H] [Coalgebra K H]
    (F : ComoduleCat.{0,0,0} K H ⥤ DifferentialStackModules M.X)
    (e : F.obj (ComoduleCat.regular K H) ≅ (Sheaf.moduleDirectImage
      (inducedEtaleRingedToposMorphism p.map hM (schemeStack_isDeligneMumford p.U))).obj
        (𝟙_ (DifferentialStackModules (schemeStack p.U))))
    (hd : ∀ V : ComoduleCat.{0,0,0} K H, Module.Finite K V →
      ∃ B : DifferentialStackModules M.X,
      (SheafOfModules.isFiniteLocallyFree (ringCatSheaf
        (structureSheafCommRing M.X.toSchPseudofunctor)) B ∧ Nonempty (L B)) ∧
      Nonempty (ExactPairing (F.obj V) B))
    {J : Type} (V : J → Scheme.{0})
    (v : ∀ j, StackInGroupoids.Hom (schemeStack (V j)) M.X)
    (hv : ∀ j, IsRepresentableWith (HoldsViaSome @Etale) (v j))
    (hj : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) M.X) (x : T),
      ∃ (j : J) (R : SpaceRep (v j) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (G : ∀ j, ModuleCat.{0} K ⥤ DifferentialStackModules (schemeStack (V j)))
    [∀ j, PreservesColimitsOfSize.{1,1} (G j)]
    (triv : ∀ j, F ⋙ Sheaf.modulePullback.{1}
      (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack (V j)).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (v j) hM (schemeStack_isDeligneMumford (V j))) ≅
      forget₂ (ComoduleCat.{0,0,0} K H) (ModuleCat.{0} K) ⋙ G j) :
    Nonempty (AffineFrameFiltration hM L p) := by
  let P := fun j => Sheaf.modulePullback.{1}
      (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack (V j)).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (v j) hM (schemeStack_isDeligneMumford (V j)))
  have flat (j : J) : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) (v j) := by
    refine ⟨(hv j).1,(hv j).2.1,?_⟩
    intro T t
    obtain ⟨R,π,hπ⟩ := (hv j).2.2 T t
    refine ⟨R,π,?_⟩
    exact inferInstanceAs (AlgebraicGeometry.Flat (yoneda.preimage (π.a ≫ R.toBase)))
  have lim (j : J) : PreservesFiniteLimits (P j) :=
    (representableFlat_modulePullback_exact (v j) hM (schemeStack_isDeligneMumford _) (flat j)).1
  have adj (j : J) : (P j).IsLeftAdjoint :=
    (Sheaf.modulePullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism (v j) hM (schemeStack_isDeligneMumford (V j)))).isLeftAdjoint
  let mon (j : J) : (P j).Monoidal := Sheaf.modulePullbackMonoidal _ _
    (inducedEtaleRingedToposMorphism (v j) hM (schemeStack_isDeligneMumford (V j)))
  have hp : JointlyReflectIsomorphisms P := by
    exact jointEtaleCharts_jointlyReflectIsomorphisms hM V v hv hj
      (fun j => schemeStack_isDeligneMumford (V j))
  refine affineFrameFiltrationOfComodules hM L p K H F e ?_ hd ?_
  · intro I cat fil D c hi hs
    exact comoduleUnionOfLocalTrivializations F P hp G triv c hi hs
  · intro A B f hf Z _
    exact pureComoduleInclusion F P hp G triv f hf Z

end HodgeAtoms
