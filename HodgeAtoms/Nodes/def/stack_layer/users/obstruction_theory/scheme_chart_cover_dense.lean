module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_local_cover_lifting.points_surjective_comp_atlas
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- The forgetful functor from scheme charts to the small étale site of X is cover-dense: every
object of the small étale site of X is covered by scheme-chart objects, via an étale presentation
of its underlying algebraic space by a scheme. -/
@[blueprint "scheme_chart_cover_dense"]
theorem schemeChart_coverDense (X : SchPseudofunctor.{u}) :
    (inducedFunctor (fun Q : SchemeChartEtaleObjectData X => Q.object)).IsCoverDense
      (etaleTopology X) := by
  refine Functor.isCoverDense_of_generate_singleton_functor_π_mem
    (G := inducedFunctor (fun Q : SchemeChartEtaleObjectData X => Q.object))
    (K := etaleTopology X) ?_
  intro W
  obtain ⟨U, a, ha⟩ := W.V.property.exists_etaleAtlas
  let p : StackInGroupoids.Hom (schemeStack U) (ofAlgSpace W.V) :=
    HodgeAtoms.Stack.ofPresheafHom a
  have hp_hom : homOfStrongTrans p = a := by
    ext b x
    rfl
  have hrep : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans (ofAlgSpace W.V).toSchPseudofunctor),
      ∃ R : SpaceRep p t, HoldsViaSome @Etale R.toBase ∧ HoldsViaSome @Surjective R.toBase := by
    intro T t
    let g : yoneda.obj T ⟶ W.V.obj := homOfStrongTrans t
    obtain ⟨Z, z, fst, hpb⟩ := ha.etale.1 g
    have hpb' : IsPullback fst (yoneda.map z) (homOfStrongTrans p) g := by
      simpa [hp_hom] using hpb
    obtain ⟨R, e, hR⟩ := exists_spaceRep_toBase_eq
      (X := AlgSpace.ofScheme.obj U) (Y := W.V) (m := p) (t := t)
      (IsAlgebraicSpace.yoneda_obj Z) hpb'
    let R' : SpaceRep p t := R
    have e' : R'.space = yoneda.obj Z := e
    have hR' : R'.toBase = eqToHom e' ≫ yoneda.map z := hR
    let π : EtalePresentation R'.space :=
      { U := Z
        a := eqToHom e'.symm
        isEtaleAtlas := EtaleAtlas.of_isIso (eqToHom e'.symm) }
    have hcomp : yoneda.preimage (π.a ≫ R'.toBase) = z := by
      simp [π, hR']
    refine ⟨R', ⟨π, ?_⟩, ⟨π, ?_⟩⟩
    · rw [hcomp]
      exact ha.etale.2 g fst z hpb
    · rw [hcomp]
      exact ha.surjective.2 g fst z hpb
  have hpE : IsRepresentableWith (HoldsViaSome @Etale) p := by
    refine ⟨fun T => isGroupoid (yoneda.obj U) T, fun T => isGroupoid W.V.obj T,
      fun T t => ?_⟩
    obtain ⟨R, hE, -⟩ := hrep T t
    exact ⟨R, hE⟩
  have hpS : IsRepresentableWith (HoldsViaSome @Surjective) p := by
    refine ⟨fun T => isGroupoid (yoneda.obj U) T, fun T => isGroupoid W.V.obj T,
      fun T t => ?_⟩
    obtain ⟨R, -, hS⟩ := hrep T t
    exact ⟨R, hS⟩
  let Q : AlgebraicSpaceEtaleObject X :=
    { V := AlgSpace.ofScheme.obj U
      v := p.vcomp W.v
      isEtale := compositionRepresentableEtale p W.v hpE W.isEtale }
  let φ : AlgSpace.ofScheme.obj U ⟶ W.V := ObjectProperty.homMk a
  let f : EtaleSiteHom Q W := ⟨φ,
    by open scoped Pseudofunctor.StrongTrans in exact Iso.refl _⟩
  let q : SchemeChartEtaleObjectData X := ⟨Q, U, Iso.refl _⟩
  let g : q.object ⟶ W := f
  refine ⟨q, g, ?_⟩
  have hcover : Presieve.singleton g ∈ etalePrecoverage X W := by
    constructor
    · intro Z h hmem
      cases hmem
      change IsEtaleSpaceHom φ
      exact isEtaleSpaceHom_of_etaleAtlas φ ha
    · intro x
      obtain ⟨y, hy⟩ := points_map_comp_etaleAtlas_surjective
        (𝟙 (yoneda.obj U)) (by
          refine ⟨⟨U, 𝟙 _, EtaleAtlas.of_isIso (𝟙 _)⟩, ?_⟩
          simpa using (inferInstance : Surjective (𝟙 U))) a ha x
      exact ⟨q.object, g, by simp, y, by
        change Points.map a y = x
        exact hy⟩
  exact CategoryTheory.Precoverage.generate_mem_toGrothendieck hcover

end HodgeAtoms.Stack
