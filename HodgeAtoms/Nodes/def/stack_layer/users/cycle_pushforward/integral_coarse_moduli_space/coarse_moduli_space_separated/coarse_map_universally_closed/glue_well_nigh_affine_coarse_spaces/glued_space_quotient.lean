module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
import TauCeti.AlgebraicGeometry.Limits.Coproduct
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_equiv_rel_quotient.stacks_02WW_general
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_local_cover_lifting.points_surjective_comp_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Quotient the disjoint union of the local schemes by an étale equivalence relation. The
resulting maps are étale and jointly surjective, and equality in the quotient is exactly the
relation on the source. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_glued_space_quotient"]
theorem glue_wellNighAffine_coarseSpaces_gluedSpace_quotient {I : Type u}
    (U : I → Scheme.{u}) (R : Scheme.{u}) (s t : R ⟶ (∐ U))
    (hRel : EtaleEquivRel s t) :
    ∃ (M' : AlgSpace.{u}) (g : ∀ i, AlgSpace.ofScheme.obj (U i) ⟶ M'),
      (∀ i, MorphismProperty.presheaf @Etale (g i).hom) ∧
      (∀ m : Points M'.obj, ∃ i : I, m ∈ Set.range (Points.map (g i).hom)) ∧
      ∀ (i j : I) (T : Scheme.{u}) (x : T ⟶ U i) (y : T ⟶ U j),
        (g i).hom.app (op T) x = (g j).hom.app (op T) y ↔
          ∃ r : T ⟶ R,
            r ≫ t = x ≫ Sigma.ι U i ∧ r ≫ s = y ≫ Sigma.ι U j := by
  obtain ⟨M', q, hAtlas, hKernel⟩ :=
    HodgeAtoms.Stack.etaleEquivRel_quotientGeneral s t hRel
  let g : ∀ i, AlgSpace.ofScheme.obj (U i) ⟶ M' :=
    fun i => AlgSpace.ofScheme.map (Sigma.ι U i) ≫ q
  refine ⟨M', g, ?_, ?_, ?_⟩
  · intro i
    change MorphismProperty.presheaf @Etale
      (yoneda.map (Sigma.ι U i) ≫ q.hom)
    have hι : MorphismProperty.presheaf @Etale (yoneda.map (Sigma.ι U i)) :=
      MorphismProperty.relative_map (F := yoneda) (P := @Etale) inferInstance
    letI : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    letI : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
    exact MorphismProperty.comp_mem _ _ _ hι hAtlas.etale
  · intro m
    obtain ⟨z, hz⟩ := HodgeAtoms.Stack.points_map_comp_etaleAtlas_surjective
      (𝟙 (yoneda.obj (∐ U)))
      (by
        refine ⟨⟨∐ U, 𝟙 _, EtaleAtlas.of_isIso (𝟙 _)⟩, ?_⟩
        simpa using (inferInstance : Surjective (𝟙 (∐ U))))
      q.hom hAtlas m
    change Points.map q.hom z = m at hz
    have hFactor : ∃ (i : I) (w : Points ((AlgSpace.ofScheme.obj (U i)).obj)),
        Points.map q.hom z = Points.map (g i).hom w := by
      refine Points.ind (motive := fun z => ∃ (i : I) (w : Points ((AlgSpace.ofScheme.obj (U i)).obj)),
        Points.map q.hom z = Points.map (g i).hom w) ?_ z
      intro p
      rcases p with ⟨K, hK, pK⟩
      have hConnected : ConnectedSpace K := by
        letI : Subsingleton K :=
          (HodgeAtoms.Stack.isSpecOfField_subsingleton hK).1
        apply connectedSpace_iff_univ.mpr
        refine ⟨?_, ?_⟩
        · obtain ⟨x⟩ := (HodgeAtoms.Stack.isSpecOfField_subsingleton hK).2
          exact ⟨x, Set.mem_univ x⟩
        · apply Set.Subsingleton.isPreconnected
          intro x _ y _
          exact Subsingleton.elim x y
      letI : ConnectedSpace K := hConnected
      let pK' : (yoneda.obj (∐ U)).obj (op K) := by
        change K ⟶ ∐ U
        exact pK
      let z' : K ⟶ ∐ U := pK'
      obtain ⟨i, hi⟩ := TauCeti.AlgebraicGeometry.exists_range_subset_range_sigmaι U z'
      let x : K ⟶ U i := IsOpenImmersion.lift (Sigma.ι U i) z' hi
      have hx : x ≫ Sigma.ι U i = z' := IsOpenImmersion.lift_fac _ _ _
      let pUi : (AlgSpace.ofScheme.obj (U i)).obj.obj (op K) := by
        change K ⟶ U i
        exact x
      let w : Points ((AlgSpace.ofScheme.obj (U i)).obj) := Points.mk ⟨K, hK, pUi⟩
      have hmap : Points.map (AlgSpace.ofScheme.map (Sigma.ι U i)).hom w =
          Points.mk ⟨K, hK, pK⟩ := by
        rw [Points.map_mk]
        apply Points.sound
        refine ⟨K, hK, 𝟙 K, 𝟙 K, ?_⟩
        change x ≫ Sigma.ι U i = pK
        exact hx
      refine ⟨i, w, ?_⟩
      calc
        Points.map q.hom (Points.mk ⟨K, hK, pK⟩) =
            Points.map q.hom (Points.map (AlgSpace.ofScheme.map (Sigma.ι U i)).hom w) := by
          rw [← hmap]
        _ = Points.map ((AlgSpace.ofScheme.map (Sigma.ι U i)).hom ≫ q.hom) w :=
          (pointsMap_comp _ _ _).symm
        _ = Points.map (g i).hom w := rfl
    rcases hFactor with ⟨i, w, hw⟩
    exact ⟨i, w, hw.symm.trans hz⟩
  · intro i j T x y
    change q.hom.app (op T) (x ≫ Sigma.ι U i) =
        q.hom.app (op T) (y ≫ Sigma.ι U j) ↔
      ∃ r : T ⟶ R,
        r ≫ t = x ≫ Sigma.ι U i ∧ r ≫ s = y ≫ Sigma.ι U j
    constructor
    · intro hxy
      let x' : (yoneda.obj (∐ U)).obj (op T) := by
        change T ⟶ ∐ U
        exact x ≫ Sigma.ι U i
      let y' : (yoneda.obj (∐ U)).obj (op T) := by
        change T ⟶ ∐ U
        exact y ≫ Sigma.ι U j
      obtain ⟨rMap, hr_t, hr_s⟩ := (hKernel.app (op T)).exists_lift
        (W := PUnit)
        (TypeCat.ofHom fun _ : PUnit.{u + 1} => x')
        (TypeCat.ofHom fun _ : PUnit.{u + 1} => y')
        (by ext _; exact hxy)
      let r : T ⟶ R := by
        change (yoneda.obj R).obj (op T)
        exact rMap.hom PUnit.unit
      have hr_t' : ((yoneda.map t).app (op T)).hom (rMap.hom PUnit.unit) = x' := by
        have h := congrArg (fun f => f.hom PUnit.unit) hr_t
        simpa using h
      have hr_s' : ((yoneda.map s).app (op T)).hom (rMap.hom PUnit.unit) = y' := by
        have h := congrArg (fun f => f.hom PUnit.unit) hr_s
        simpa using h
      refine ⟨r, ?_, ?_⟩
      · simpa [r, x'] using hr_t'
      · simpa [r, y'] using hr_s'
    · rintro ⟨r, hr_t, hr_s⟩
      have hqs : q.hom.app (op T) (r ≫ t) = q.hom.app (op T) (r ≫ s) := by
        have h := congrArg (fun f => f r) (hKernel.app (op T)).w
        exact h
      calc
        q.hom.app (op T) (x ≫ Sigma.ι U i) = q.hom.app (op T) (r ≫ t) := by
          rw [hr_t]
        _ = q.hom.app (op T) (r ≫ s) := hqs
        _ = q.hom.app (op T) (y ≫ Sigma.ι U j) := by rw [hr_s]

end HodgeAtoms.Stack
