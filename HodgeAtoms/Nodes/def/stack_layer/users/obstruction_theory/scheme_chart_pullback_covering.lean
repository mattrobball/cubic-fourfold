module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_local_cover_lifting.points_surjective_comp_atlas
import HodgeAtoms.Nodes.def.stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Every étale covering presieve on the image of a scheme-chart object has an étale covering
refinement by arrows from scheme-chart objects. -/
@[blueprint "scheme_chart_pullback_covering"]
theorem schemeChart_pullbackCovering (X : SchPseudofunctor.{u})
    {S : InducedCategory (AlgebraicSpaceEtaleObject X)
      (fun Q : SchemeChartEtaleObjectData X => Q.object)}
    {R : Presieve
      ((inducedFunctor (fun Q : SchemeChartEtaleObjectData X => Q.object)).obj S)}
    (hR : R ∈ etalePrecoverage X
      ((inducedFunctor (fun Q : SchemeChartEtaleObjectData X => Q.object)).obj S)) :
    let F := inducedFunctor (fun Q : SchemeChartEtaleObjectData X => Q.object)
    ∃ Q : Presieve S, Presieve.map F Q ∈ etalePrecoverage X (F.obj S) ∧
      Presieve.map F Q ≤ (Sieve.generate R).arrows := by
  let F := inducedFunctor (fun Q : SchemeChartEtaleObjectData X => Q.object)
  let Q : Presieve S := fun {T} f =>
    ∃ (W : AlgebraicSpaceEtaleObject X) (r : W ⟶ F.obj S), R r ∧
      ∃ (a : F.obj T ⟶ W), IsEtaleSpaceHom (EtaleSiteHom.φ a) ∧ a ≫ r = F.map f
  have hQcover : Presieve.map F Q ∈ etalePrecoverage X (F.obj S) := by
    constructor
    · intro T f hf
      cases hf with
      | of hmem =>
        rcases hmem with ⟨W, r, hr, a, ha, hcomp⟩
        rw [← hcomp]
        exact isEtaleSpaceHom_comp _ _ ha (hR.1 r hr)
    · intro x
      obtain ⟨W, r, hr, y, hy⟩ := hR.2 x
      obtain ⟨U, a, ha⟩ := W.V.property.exists_etaleAtlas
      let φ : AlgSpace.ofScheme.obj U ⟶ W.V := ObjectProperty.homMk a
      let p : (schemeStack U).toSchPseudofunctor.StrongTrans
          (ofAlgSpace W.V).toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom φ.hom
      have hp : IsRepresentableWith (HoldsViaSome @Etale) p :=
        (isEtaleSpaceHom_iff _).1 (isEtaleSpaceHom_of_etaleAtlas φ ha)
      let W' : AlgebraicSpaceEtaleObject X :=
        { V := AlgSpace.ofScheme.obj U
          v := p.vcomp W.v
          isEtale := compositionRepresentableEtale p W.v hp W.isEtale }
      let g : EtaleSiteHom W' W :=
        ⟨φ, by open scoped Pseudofunctor.StrongTrans in exact Iso.refl _⟩
      let q : SchemeChartEtaleObjectData X := ⟨W', U, Iso.refl _⟩
      let qI : InducedCategory (AlgebraicSpaceEtaleObject X)
          (fun Q : SchemeChartEtaleObjectData X => Q.object) := q
      let e : qI ⟶ S := InducedCategory.homMk (g ≫ r)
      obtain ⟨z, hz⟩ := points_map_comp_etaleAtlas_surjective
        (𝟙 (yoneda.obj U)) (by
          refine ⟨⟨U, 𝟙 _, EtaleAtlas.of_isIso (𝟙 _)⟩, ?_⟩
          simpa using (inferInstance : Surjective (𝟙 U))) a ha y
      let z' : Points (AlgSpace.ofScheme.obj U).obj := by
        simpa only [AlgSpace.ofScheme_obj_obj] using z
      have hz' : Points.map φ.hom z' = y := by
        change Points.map a z = y
        exact hz
      have hqe : Q e := ⟨W, r, hr, g, isEtaleSpaceHom_of_etaleAtlas φ ha, rfl⟩
      refine ⟨W', F.map e, Presieve.map.of hqe, z', ?_⟩
      change Points.map (φ.hom ≫ (EtaleSiteHom.φ r).hom) z' = x
      rw [pointsMap_comp, hz', hy]
  have hQrefines : Presieve.map F Q ≤ (Sieve.generate R).arrows := by
    intro T f hf
    cases hf with
    | of hg =>
      rcases hg with ⟨W, r, hr, a, ha, hcomp⟩
      exact ⟨W, a, r, hr, hcomp⟩
  exact ⟨Q, hQcover, hQrefines⟩

end HodgeAtoms.Stack
