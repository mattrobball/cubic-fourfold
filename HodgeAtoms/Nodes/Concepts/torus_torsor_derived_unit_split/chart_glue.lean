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
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.chart_module
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.affine_dense
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.glue_retraction
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.sections_map

public section

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Glue retractions on rings of functions by evaluating at compatible
section pairs indexed by a family containing all affine scheme charts. -/
theorem split_module_epsilon_of_chart_retractions {X Y : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {I : Type*} (A B : I → Scheme.{u})
    (v : ∀ i, (schemeStack (A i)).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hv : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (W : I → AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (j : ∀ i, yoneda.obj (B i) ≅ (W i).V.obj)
    (π : ∀ i, B i ⟶ A i)
    (r : ∀ i, Γ(B i, ⊤) →+ Γ(A i, ⊤))
    (hl : ∀ i b a, r i ((π i).appTop.hom b * a) = b * r i a)
    (hr : ∀ i b, r i ((π i).appTop.hom b) = b) :
    let V (i : I) : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj (A i), v i, hv i⟩
    ∀ (s : ∀ i, (sectionPairPresheaf q (V i) hX hY).obj (op (W i))),
      (∀ i, (j i).hom ≫ (s i).1.hom = yoneda.map (π i)) →
      (∀ (U : Scheme.{u}) [IsAffine U] (w : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        (hw : IsRepresentableWith (HoldsViaSome @Etale) w),
          ∃ i, V i = ⟨AlgSpace.ofScheme.obj U, w, hw⟩) →
      (∀ i i' (d : V i ⟶ V i'),
        ∃ (f : W i ⟶ W i') (u : B i ⟶ B i') (k : A i ⟶ A i'),
          (sectionPairPresheaf q (V i') hX hY).map f.op (s i') =
            ((sectionPairFunctor q hX hY).map d).hom.app (op (W i)) (s i) ∧
          yoneda.map u ≫ (j i').hom = (j i).hom ≫ f.φ.hom ∧ yoneda.map k = d.φ.hom ∧
          ∀ a, k.appTop.hom (r i' a) = r i (u.appTop.hom a)) →
      Nonempty (SplitMono (moduleDirectImageLaxMonoidalEpsilon
        (inducedEtaleRingedToposMorphism q hX hY))) := by
  intro V s hj hcov hlift
  let P : ObjectProperty (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    fun Z => ∃ i, V i = Z
  haveI : P.ι.IsCoverDense (etaleTopology X.toSchPseudofunctor) :=
    coverDense_affine_scheme_charts P hcov
  haveI : (inducedFunctor V).IsCoverDense (etaleTopology X.toSchPseudofunctor) := by
    constructor
    intro Z
    refine (etaleTopology _).superset_covering ?_ (P.ι.is_cover_of_isCoverDense _ Z)
    rintro T f ⟨⟨⟨Z', ⟨i, rfl⟩⟩, a, b, he⟩⟩
    exact ⟨⟨i, a, b, he⟩⟩
  choose a ha hta using fun i => exists_structureSheaf_schemeChart_equiv
    (X := X) (V i) (U := A i) (Iso.refl _)
  choose b hb htb using fun i => exists_structureSheaf_schemeChart_equiv
    (X := Y) (W i) (U := B i) (ObjectProperty.isoMk _ (j i).symm)
  choose ρ hρ he using fun i => torsor_chart_module_retraction q hX hY (V i) (W i)
    (s i) (𝟙 (yoneda.obj (A i))) (j i).hom (π i)
    ((Category.comp_id _).trans (hj i).symm) (r i) (hl i) (hr i) (a i) (b i)
    (ha i) (hb i) (hta i)
  refine splitMono_of_coverDense_module_retraction (inducedFunctor V)
    (moduleDirectImageLaxMonoidalEpsilon (inducedEtaleRingedToposMorphism q hX hY)) ρ hρ ?_
  intro i i' d x
  obtain ⟨f, u, k, hf, hu, hk, hn⟩ := hlift i i' d.hom
  let O := structureSheafCommRing Y.toSchPseudofunctor
  let F := SheafOfModules.toSheaf (ringCatSheaf O) ⋙
    sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})
  have hE := evaluateDirectImageSection_chart_change q hX hY (s i) (s i') d.hom f hf
    (F.obj (SheafOfModules.unit (ringCatSheaf O))) x
  have hA := schemeChart_sections_map (X := X) (𝟙 (yoneda.obj (A i')))
    (𝟙 (yoneda.obj (A i))) d.hom k
    ((Category.comp_id _).trans (hk.trans (Category.id_comp _).symm))
    (a i') (a i) (ha i') (ha i) (hta i')
  have hB := schemeChart_sections_map (X := Y) (j i').hom (j i).hom f u hu
    (b i') (b i) (hb i') (hb i) (htb i')
  apply (a i).injective
  refine (he i _).trans (Eq.trans ?_ (hA (ρ i' x)).symm)
  rw [he i', hn]
  apply congrArg (r i)
  exact (congrArg (b i) hE).trans (hB _)

end HodgeAtoms.Stack
