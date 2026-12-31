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

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

open HodgeAtoms.Stack
namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- For a family of cartesian section pairs presented by schemes, the identifications of the structure sheaf and its direct image with functions respect all changes of presentation, the module action and the unit. -/
theorem frameChartFunctionEquivalences {X Y : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {I : Type*} (A B : I → Scheme.{u})
    (v : ∀ i, (schemeStack (A i)).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hv : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (W : I → AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (j : ∀ i, yoneda.obj (B i) ≅ (W i).V.obj)
    (π : ∀ i, B i ⟶ A i) :
    let V (i : I) : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj (A i), v i, hv i⟩
    ∀ (s : ∀ i, (sectionPairPresheaf q (V i) hX hY).obj (op (W i))),
      (∀ i, (j i).hom ≫ (s i).1.hom = yoneda.map (π i)) →
      (∀ i (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor),
        Function.Bijective (fun f : U ⟶ W i => (sectionPairPresheaf q (V i) hX hY).map f.op (s i))) →
      let R := structureSheafCommRing X.toSchPseudofunctor
      let P := structureSheafCommRing Y.toSchPseudofunctor
      let φ := inducedEtaleRingedToposMorphism q hX hY
      let M := (moduleDirectImage φ).obj (SheafOfModules.unit (ringCatSheaf P))
      ∃ (a : ∀ i, R.obj.obj (op (V i)) ≃+* Γ(A i, ⊤))
        (E : ∀ i, M.val.obj (op (V i)) ≃+ Γ(B i, ⊤)),
        (∀ i (b : (ringCatSheaf R).obj.obj (op (V i))) (x : M.val.obj (op (V i))),
          E i (b • x) = (π i).appTop.hom (a i b) * E i x) ∧
        (∀ i x, E i ((moduleDirectImageLaxMonoidalEpsilon φ).val.app (op (V i)) x) =
          (π i).appTop.hom (a i x)) ∧
        (∀ i i' (d : V i ⟶ V i') (k : A i ⟶ A i'), yoneda.map k = d.φ.hom →
          ∀ x, a i (R.obj.map d.op x) = k.appTop.hom (a i' x)) ∧
        ∀ i i' (d : V i ⟶ V i') (f : W i ⟶ W i') (u : B i ⟶ B i'),
          (sectionPairPresheaf q (V i') hX hY).map f.op (s i') =
            ((sectionPairFunctor q hX hY).map d).hom.app (op (W i)) (s i) →
          yoneda.map u ≫ (j i').hom = (j i).hom ≫ f.φ.hom →
          ∀ x, E i (M.val.map d.op x) = u.appTop.hom (E i' x) := by
  intro V s hj hc R P φ M
  choose a ha hta using fun i => exists_structureSheaf_schemeChart_equiv
    (X := X) (V i) (U := A i) (Iso.refl _)
  choose b hb htb using fun i => exists_structureSheaf_schemeChart_equiv
    (X := Y) (W i) (U := B i) (ObjectProperty.isoMk _ (j i).symm)
  choose E he hsm hunit using fun i => frameFunctionsOnChart q hX hY (V i) (W i)
    (s i) (𝟙 (yoneda.obj (A i))) (j i).hom (π i)
    ((Category.comp_id _).trans (hj i).symm) (hc i) (a i) (b i)
    (ha i) (hb i) (hta i)
  refine ⟨a,E,hsm,hunit,?_,?_⟩
  · intro i i' d k hk
    exact schemeChart_sections_map (X := X) (𝟙 (yoneda.obj (A i')))
      (𝟙 (yoneda.obj (A i))) d k
      ((Category.comp_id _).trans (hk.trans (Category.id_comp _).symm))
      (a i') (a i) (ha i') (ha i) (hta i')
  intro i i' d f u hf hu x
  let O := structureSheafCommRing Y.toSchPseudofunctor
  let F := SheafOfModules.toSheaf (ringCatSheaf O) ⋙
    sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})
  have hE := evaluateDirectImageSection_chart_change q hX hY (s i) (s i') d f hf
    (F.obj (SheafOfModules.unit (ringCatSheaf O))) x
  have hB := schemeChart_sections_map (X := Y) (j i').hom (j i).hom f u hu
    (b i') (b i) (hb i') (hb i) (htb i')
  rw [he i, he i']
  exact (congrArg (b i) hE).trans (hB _)

end HodgeAtoms
