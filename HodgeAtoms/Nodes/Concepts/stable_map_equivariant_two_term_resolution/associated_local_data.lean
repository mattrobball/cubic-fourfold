module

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

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_class

public import TauCeti.Algebra.Coalgebra.Comodule.Preadditive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_amplitude

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.cotensor
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.finite_free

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
/-- A natural coaction which becomes the regular coaction on a jointly surjective étale scheme cover yields a comodule functor taking the regular comodule to the specified module, with finite locally free linearized duals when the finite equalizers are linearized and the chart functors preserve colimits and the unit. -/
theorem frameAssociatedModulesOfLocalData
    {M : StackOver (Spec (CommRingCat.of ℂ))} (hM : IsDeligneMumford M.X)
    {T : Over (Spec (CommRingCat.of ℂ))} [GrpObj T]
    (a : DmStackGroupAction (G := T) M.X M.toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct T M).X)
    (ht : IsDeligneMumford (tripDom (G := T) M.toBase))
    (X : DifferentialStackModules M.X)
    (H : Type) [AddCommMonoid H] [Module ℂ H] [Coalgebra ℂ H]
    (N : ModuleCat.{0} ℂ ⥤ DifferentialStackModules M.X)
    {J : Type} (V : J → Scheme.{0})
    (v : ∀ j, StackInGroupoids.Hom (schemeStack (V j)) M.X)
    (hv : ∀ j, IsRepresentableWith (HoldsViaSome @Etale) (v j))
    (hj : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) M.X) (x : T),
      ∃ (j : J) (R : SpaceRep (v j) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (G : ∀ j, ModuleCat.{0} ℂ ⥤ DifferentialStackModules (schemeStack (V j)))
    [∀ j, PreservesColimitsOfSize.{1,1} (G j)]
    (η : ∀ j, (G j).obj (ModuleCat.of ℂ ℂ) ≅ 𝟙_ (DifferentialStackModules (schemeStack (V j)))) :
    let L := fun B => DmStackModuleLinearization (Spec (CommRingCat.of ℂ)) T hM a hG ht B
    let P := fun j => Sheaf.modulePullback.{1}
      (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack (V j)).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (v j) hM (schemeStack_isDeligneMumford (V j)))
    letI : AddCommGroup H := Module.addCommMonoidToAddCommGroup ℂ
    let U := forget₂ (ComoduleCat.{0,0,0} ℂ H) (ModuleCat.{0} ℂ)
    let R := tensorRight (ModuleCat.of ℂ H)
    let Δ := Coalgebra.comul (R := ℂ) (A := H)
    ∀ (δ : N ⟶ R ⋙ N) (i : X ⟶ N.obj (ModuleCat.of ℂ H))
      (b : ∀ j, (G j).obj (ModuleCat.of ℂ H) ≅ (P j).obj X)
      (e : ∀ j, R ⋙ G j ≅ N ⋙ P j),
      (∀ j, (b j).hom ≫ (P j).map i =
        (G j).map (ModuleCat.ofHom Δ) ≫ (e j).hom.app (ModuleCat.of ℂ H)) →
      (∀ j (V : ModuleCat.{0} ℂ), (e j).hom.app V ≫ (P j).map (δ.app V) =
        (G j).map (ModuleCat.ofHom ((TensorProduct.assoc ℂ V H H).symm.toLinearMap ∘ₗ
          Δ.lTensor V)) ≫ (e j).hom.app (R.obj V)) →
      let f : U ⋙ N ⟶ U ⋙ R ⋙ N :=
        Functor.whiskerRight (comoduleCoactionTransformation ℂ H) N
      let F := equalizer f (Functor.whiskerLeft U δ)
      (∀ W : ComoduleCat.{0,0,0} ℂ H, Module.Finite ℂ W → Nonempty (L (F.obj W))) →
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Module ℂ H) (_ : Coalgebra ℂ H)
    (F : ComoduleCat.{0,0,0} ℂ H ⥤ DifferentialStackModules M.X)
    (_ : F.obj (ComoduleCat.regular ℂ H) ≅ X)
    (_ : ∀ V : ComoduleCat.{0,0,0} ℂ H, Module.Finite ℂ V →
      ∃ B : DifferentialStackModules M.X,
      (SheafOfModules.isFiniteLocallyFree (ringCatSheaf
        (structureSheafCommRing M.X.toSchPseudofunctor)) B ∧ Nonempty (L B)) ∧
      Nonempty (ExactPairing (F.obj V) B))
    (J : Type) (V : J → Scheme.{0})
    (v : ∀ j, StackInGroupoids.Hom (schemeStack (V j)) M.X)
    (_ : ∀ j, IsRepresentableWith (HoldsViaSome @Etale) (v j))
    (_ : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) M.X) (x : T),
      ∃ (j : J) (R : SpaceRep (v j) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (G : ∀ j, ModuleCat.{0} ℂ ⥤ DifferentialStackModules (schemeStack (V j)))
    (_ : ∀ j, PreservesColimitsOfSize.{1,1} (G j)), Nonempty (∀ j, F ⋙ Sheaf.modulePullback.{1}
      (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack (V j)).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (v j) hM (schemeStack_isDeligneMumford (V j))) ≅
      forget₂ (ComoduleCat.{0,0,0} ℂ H) (ModuleCat.{0} ℂ) ⋙ G j) := by
  let : AddCommGroup H := Module.addCommMonoidToAddCommGroup ℂ
  intro L P U R Δ δ i b e hi hδ f F hlin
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
  have hp : JointlyReflectIsomorphisms P := by
    exact jointEtaleCharts_jointlyReflectIsomorphisms hM V v hv hj
      (fun j => schemeStack_isDeligneMumford (V j))
  obtain ⟨⟨ereg⟩, he⟩ := comoduleDescentOfCoaction (K := ℂ) (H := H) P hp X N G δ i b e hi hδ
  let tr := fun j => Classical.choice (he j)
  refine ⟨H, inferInstance, inferInstance, inferInstance, F, ereg, ?_, J, V, v, hv, hj, G,
    fun j => inferInstance, ⟨tr⟩⟩
  intro W hw
  obtain ⟨l⟩ := hlin W hw
  have : Module.Finite ℂ (U.obj W) := hw
  exact frameComoduleDual hM a hG ht (F.obj W) l V v hv hj (U.obj W) G η
    (fun j => (tr j).app W)

end HodgeAtoms
