module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_cartesian_hom_equiv
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
import Mathlib.Tactic.Choose
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusAffineEvaluation.structure_sheaf_scheme_chart_sections
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.eval_change
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_functions
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.affine_dense
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.glue_retraction
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.sections_map

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_test_chart
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_test_chart
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_affine_sections.api
import HodgeAtoms.Nodes.def.stack_layer.represented_global_sections_evaluation.api

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

open HodgeAtoms.Stack
namespace HodgeAtoms

attribute [local instance] FrameTestSystem.act

set_option backward.isDefEq.respectTransparency false in
/-- An affine scheme with a map to the stack. The map need not be étale. -/
structure FrameAffineTest (X : StackInGroupoids.{0}) where
  U : Scheme.{0}
  v : StackInGroupoids.Hom (schemeStack U) X
  [aff : IsAffine U]

set_option backward.isDefEq.respectTransparency false in
/-- On the étale members of a test system the atlas module is identified with functions on the comparison schemes. These identifications preserve scalar evaluation and turn restrictions into the changes induced by the classifying map. -/
theorem frameTestFunctions
    {S : Scheme.{0}} {P Z : StackInGroupoids.{0}} {G : SchPseudofunctor.{0}}
    {z : Z.toSchPseudofunctor ⟶ G} {e : (schemeStack S).toSchPseudofunctor ⟶ G}
    {H : Grp (Over S)} {I : Type*} {A : I → Scheme.{0}}
    {v : ∀ i, StackInGroupoids.Hom (schemeStack (A i)) Z}
    (D : FrameTestSystem z e H A v)
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (q : P.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (L : P.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{1,0} z e)
    (θ : q ≅ L ≫ TauCeti.Stack.twoFiberProduct.fst.{1,0} z e)
    (hL : ∀ A : Scheme.{0}ᵒᵖ, (L.app ⟨A⟩).toFunctor.IsEquivalence)
    {J : Type*} (m : J → I)
    (hv : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v (m i)))
    (hR : ∀ i, Nonempty (SpaceRep q (v (m i)))) :
    let V (i : J) : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj (A (m i)), v (m i), hv i⟩
    let R := structureSheafCommRing Z.toSchPseudofunctor
    let O := structureSheafCommRing P.toSchPseudofunctor
    let φ := inducedEtaleRingedToposMorphism q hZ hP
    let M := (moduleDirectImage φ).obj (SheafOfModules.unit (ringCatSheaf O))
    ∃ (a : ∀ i, R.obj.obj (op (V i)) ≃+* Γ(A (m i), ⊤))
      (E : ∀ i, M.val.obj (op (V i)) ≃+ Γ((D.W (m i)).left, ⊤)),
      (∀ i (b : (ringCatSheaf R).obj.obj (op (V i))) (x : M.val.obj (op (V i))),
        E i (b • x) = (D.π (m i)).left.appTop.hom (a i b) * E i x) ∧
      (∀ i c, a i (chartRingSection Z (V i) c) =
        representedGlobalSectionsEvaluation (A (m i)) c) ∧
      ∀ i i' (d : V i ⟶ V i'),
        ∃ (u : D.W (m i) ⟶ D.W (m i')) (k : A (m i) ⟶ A (m i'))
          (β : ∀ (T : Scheme.{0}) (p : T ⟶ A (m i)),
            (((v (m i)).vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨p⟩⟩ ⟶
            (((v (m i')).vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨p ≫ k⟩⟩),
          yoneda.map k = d.φ.hom ∧
          (∀ T p, β T p ≍ (z.app ⟨op T⟩).toFunctor.map (d.α (op T) p).hom) ∧
          FrameTestEffect D (m i) (m i') k β u ∧
          ∀ x, E i (M.val.map d.op x) = u.left.appTop.hom (E i' x) := by
  intro V R O φ M
  choose W j s hg hc using fun i =>
    frameTestChartExists D hP hZ q L θ hL (m i) (hv i) (hR i).some
  choose a ha hta using fun i => exists_structureSheaf_schemeChart_equiv
    (X := Z) (V i) (U := A (m i)) (Iso.refl _)
  choose b hb htb using fun i => exists_structureSheaf_schemeChart_equiv
    (X := P) (W i) (U := (D.W (m i)).left) (ObjectProperty.isoMk _ (j i).symm)
  choose E he hsm hunit using fun i => frameFunctionsOnChart q hZ hP (V i) (W i)
    (s i) (𝟙 (yoneda.obj (A (m i)))) (j i).hom (D.π (m i)).left
    ((Category.comp_id _).trans (hg i).1.symm) (hc i) (a i) (b i)
    (ha i) (hb i) (hta i)
  refine ⟨a,E,hsm,?_,?_⟩
  · intro i c
    rw [chartRingSection_eq,ha,representedGlobalSectionsEvaluation_apply]
    rfl
  intro i i' d
  obtain ⟨f,u,k,β,hf,hu,hk,hβ,heff⟩ :=
    frameTestChartChange D hP hZ q L θ (m i) (m i') (hv i) (hv i') (W i) (W i')
      (j i) (j i') (s i) (s i') (hg i) (hg i') (hc i' (W i)) d
  refine ⟨u,k,β,hk,hβ,heff,?_⟩
  intro x
  let F := SheafOfModules.toSheaf (ringCatSheaf O) ⋙
    sheafCompose (etaleTopology P.toSchPseudofunctor) (forget AddCommGrpCat.{1})
  have hE := evaluateDirectImageSection_chart_change q hZ hP (s i) (s i') d f hf
    (F.obj (SheafOfModules.unit (ringCatSheaf O))) x
  have hB := schemeChart_sections_map (X := P) (j i').hom (j i).hom f u.left hu
    (b i') (b i) (hb i') (hb i) (htb i')
  rw [he i,he i']
  exact (congrArg (b i) hE).trans (hB _)

end HodgeAtoms
