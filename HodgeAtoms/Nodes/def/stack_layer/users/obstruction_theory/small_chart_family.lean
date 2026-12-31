module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.CategoryTheory.EssentiallySmall
import TauCeti.CategoryTheory.Sites.Descent.Discrete
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_local_cover_lifting.points_surjective_comp_atlas
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_chart_object.over_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart_site_point_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.def.stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.def.stack_layer.points.map
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition

/-!
# A `u`-small cover-dense family of scheme objects

For an algebraic space `X` (in universe `u`), the étale site of scheme objects of `X` (with stored
charts) has a family of objects indexed by a type in universe `u` that is cover-dense: every
scheme object is covered by arrows factoring through members of the family. The family: fix one
étale atlas `S → X` by a scheme; take a small skeleton of the category of affine schemes étale over
`S` (Mathlib, `essentiallySmall_costructuredArrow_Spec`), each composed with `S → X`. A scheme
object `V` is covered by affine opens of étale atlases of the refinements of `V` and `S`
given by `atlasOpenChart_site_point_lift`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

/-- The object of the small étale site obtained from `Q` by composing its structure map with an
étale morphism of algebraic spaces `ψ : V ⟶ Q.V`. Declared as an `abbrev` (transparent) so that its
chart space `.V` is definitionally `V` in public statements and client files (e.g.
`etaleRestrictHom_φ`). -/
noncomputable abbrev etaleRestrict {Y : SchPseudofunctor.{u}} (Q : AlgebraicSpaceEtaleObject Y)
    {V : AlgSpace.{u}} (ψ : V ⟶ Q.V) (hψ : IsEtaleSpaceHom ψ) : AlgebraicSpaceEtaleObject Y :=
  ⟨V, (Pseudofunctor.ofPresheafMap ψ.hom ≫ (Q.v : (ofAlgSpace Q.V).toSchPseudofunctor ⟶ Y) :
      (ofAlgSpace V).toSchPseudofunctor ⟶ Y),
    compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff ψ).1 hψ) Q.isEtale⟩

/-- The morphism `etaleRestrict Q ψ ⟶ Q` with underlying morphism `ψ`. -/
noncomputable def etaleRestrictHom {Y : SchPseudofunctor.{u}} (Q : AlgebraicSpaceEtaleObject Y)
    {V : AlgSpace.{u}} (ψ : V ⟶ Q.V) (hψ : IsEtaleSpaceHom ψ) : etaleRestrict Q ψ hψ ⟶ Q :=
  (⟨ψ, Iso.refl _⟩ : EtaleSiteHom (etaleRestrict Q ψ hψ) Q)

/-- The underlying morphism of algebraic spaces of `etaleRestrictHom Q ψ hψ` is `ψ`. -/
theorem etaleRestrictHom_φ {Y : SchPseudofunctor.{u}} (Q : AlgebraicSpaceEtaleObject Y)
    {V : AlgSpace.{u}} (ψ : V ⟶ Q.V) (hψ : IsEtaleSpaceHom ψ) :
    EtaleSiteHom.φ (etaleRestrictHom Q ψ hψ) = ψ := by rfl

/-- The étale chart of `Y` over an affine scheme étale over `S`, through a chart `p` of `Y`
by `S`. -/
private noncomputable def affineEtaleChart {Y : SchPseudofunctor.{u}} {S : Scheme.{u}}
    (p : (ofAlgSpace (AlgSpace.ofScheme.obj S)).toSchPseudofunctor ⟶ Y)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (c : MorphismProperty.CostructuredArrow (@Etale : MorphismProperty Scheme.{u}) ⊤ Scheme.Spec S) :
    AlgebraicSpaceEtaleObject Y :=
  etaleRestrict (⟨AlgSpace.ofScheme.obj S, p, hp⟩ : AlgebraicSpaceEtaleObject Y)
    (AlgSpace.ofScheme.map c.hom)
    ((schemeYoneda_morphism_isEtale_iff S _ c.hom).1 (by have := c.prop; infer_instance))

/-- An étale atlas of an algebraic space gives a chart of its stack that is representable,
étale and surjective. -/
private theorem atlas_isRepresentable (W : AlgSpace.{u}) {U : Scheme.{u}}
    (a : yoneda.obj U ⟶ W.obj) (ha : EtaleAtlas a) :
    IsRepresentableWith (HoldsViaSome @Etale)
        (show StackInGroupoids.Hom (schemeStack U) (ofAlgSpace W) from ofPresheafHom a) ∧
      IsRepresentableWith (HoldsViaSome @Surjective)
        (show StackInGroupoids.Hom (schemeStack U) (ofAlgSpace W) from ofPresheafHom a) := by
  let p : StackInGroupoids.Hom (schemeStack U) (ofAlgSpace W) :=
    HodgeAtoms.Stack.ofPresheafHom a
  have hp_hom : homOfStrongTrans p = a := by
    ext b x
    rfl
  have hrep : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans (ofAlgSpace W).toSchPseudofunctor),
      ∃ R : SpaceRep p t, HoldsViaSome @Etale R.toBase ∧ HoldsViaSome @Surjective R.toBase := by
    intro T t
    let g : yoneda.obj T ⟶ W.obj := homOfStrongTrans t
    obtain ⟨Z, z, fst, hpb⟩ := ha.etale.1 g
    have hpb' : IsPullback fst (yoneda.map z) (homOfStrongTrans p) g := by
      simpa [hp_hom] using hpb
    obtain ⟨R, e, hR⟩ := exists_spaceRep_toBase_eq
      (X := AlgSpace.ofScheme.obj U) (Y := W) (m := p) (t := t)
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
  refine ⟨⟨fun T => isGroupoid (yoneda.obj U) T, fun T => isGroupoid W.obj T,
    fun T t => ?_⟩, ⟨fun T => isGroupoid (yoneda.obj U) T, fun T => isGroupoid W.obj T,
    fun T t => ?_⟩⟩
  · obtain ⟨R, hE, -⟩ := hrep T t
    exact ⟨R, hE⟩
  · obtain ⟨R, -, hS⟩ := hrep T t
    exact ⟨R, hS⟩

/-- Public form of `atlas_isRepresentable`: an étale atlas of an algebraic space gives a chart of
its stack that is representable, étale and surjective. -/
theorem atlas_isRepresentable_public (W : AlgSpace.{u}) {U : Scheme.{u}}
    (a : yoneda.obj U ⟶ W.obj) (ha : EtaleAtlas a) :
    IsRepresentableWith (HoldsViaSome @Etale)
        (show StackInGroupoids.Hom (schemeStack U) (ofAlgSpace W) from ofPresheafHom a) ∧
      IsRepresentableWith (HoldsViaSome @Surjective)
        (show StackInGroupoids.Hom (schemeStack U) (ofAlgSpace W) from ofPresheafHom a) :=
  atlas_isRepresentable W a ha

/-- Core covering step: every point of every object `Q` of the small étale site of `X` is hit by
a morphism to `Q` from the chart of some affine scheme étale over the atlas `S`, at a scheme
point of that affine scheme. -/
private theorem exists_affineEtaleChart_point_lift (X : AlgSpace.{u}) {S : Scheme.{u}}
    (p : (ofAlgSpace (AlgSpace.ofScheme.obj S)).toSchPseudofunctor ⟶
      (ofAlgSpace X).toSchPseudofunctor)
    (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (Q : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor) (x : Points Q.V.obj) :
    ∃ (c : MorphismProperty.CostructuredArrow (@Etale : MorphismProperty Scheme.{u}) ⊤ Scheme.Spec S)
      (f : affineEtaleChart p hEt c ⟶ Q) (d : Scheme.Spec.obj c.left),
      Points.map (EtaleSiteHom.φ f).hom (schemePoint _ d) = x := by
  have hDM : IsDeligneMumford (ofAlgSpace X) := algebraicSpace_isDeligneMumford X
  let base : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj S, p, hEt⟩
  obtain ⟨Z, f, g, z, hz⟩ := atlasOpenChart_site_point_lift (Y := ofAlgSpace X) base hSurj Q x
  obtain ⟨Ua, a, ha⟩ := Z.V.property.exists_etaleAtlas
  obtain ⟨ua, hua⟩ := etaleAtlas_points_surjective a ha z
  let 𝒰 := Ua.affineOpenCover
  let j := 𝒰.openCover.idx ua
  obtain ⟨d, hd⟩ := 𝒰.openCover.covers ua
  let ιj : Spec (𝒰.X j) ⟶ Ua := 𝒰.f j
  let φatlas : AlgSpace.ofScheme.obj Ua ⟶ Z.V := ObjectProperty.homMk a
  have he_ι : IsEtaleSpaceHom (AlgSpace.ofScheme.map ιj) :=
    (schemeYoneda_morphism_isEtale_iff Ua _ ιj).1 inferInstance
  have he_atlas : IsEtaleSpaceHom φatlas := isEtaleSpaceHom_of_etaleAtlas φatlas ha
  let π : AlgSpace.ofScheme.obj (Spec (𝒰.X j)) ⟶ Z.V := AlgSpace.ofScheme.map ιj ≫ φatlas
  have hπ : IsEtaleSpaceHom π := isEtaleSpaceHom_comp _ _ he_ι he_atlas
  have hg : IsEtaleSpaceHom (EtaleSiteHom.φ g) := etaleSiteHom_isEtale (ofAlgSpace X) hDM g
  let ψ : AlgSpace.ofScheme.obj (Spec (𝒰.X j)) ⟶ AlgSpace.ofScheme.obj S :=
    π ≫ EtaleSiteHom.φ g
  let t : Spec (𝒰.X j) ⟶ S := AlgSpace.ofScheme.preimage ψ
  have ht_map : AlgSpace.ofScheme.map t = ψ := AlgSpace.ofScheme.map_preimage ψ
  have ht : Etale t := (schemeYoneda_morphism_isEtale_iff S _ t).2 (by
    rw [ht_map]
    exact isEtaleSpaceHom_comp _ _ hπ hg)
  let c : MorphismProperty.CostructuredArrow (@Etale : MorphismProperty Scheme.{u}) ⊤
      Scheme.Spec S :=
    MorphismProperty.CostructuredArrow.mk (A := Opposite.op (𝒰.X j)) ⊤ t ht
  obtain ⟨k, hk, -⟩ := etaleSite_overLift (W := affineEtaleChart p hEt c) (V := Z)
    (U := base) (etaleRestrictHom base (AlgSpace.ofScheme.map c.hom)
      ((schemeYoneda_morphism_isEtale_iff S _ c.hom).1 (by have := c.prop; infer_instance))) g π (by
      rw [etaleRestrictHom_φ]
      exact ht_map.symm)
  refine ⟨c, k ≫ f, d, ?_⟩
  have hφ : (EtaleSiteHom.φ (k ≫ f)).hom = yoneda.map ιj ≫ a ≫ (EtaleSiteHom.φ f).hom := by
    change (EtaleSiteHom.φ k).hom ≫ (EtaleSiteHom.φ f).hom = _
    rw [hk]
    change ((AlgSpace.ofScheme.map ιj).hom ≫ a) ≫ _ = _
    rw [AlgSpace.ofScheme_map_hom, Category.assoc]
  rw [hφ, pointsMap_comp]
  change Points.map (a ≫ (EtaleSiteHom.φ f).hom)
    (Points.map (yoneda.map ιj) (schemePoint (Spec (𝒰.X j)) d)) = x
  rw [schemePoint_map, pointsMap_comp]
  change Points.map (EtaleSiteHom.φ f).hom (Points.map a (schemePoint Ua (𝒰.openCover.f j d))) = x
  rw [hd]
  exact (congrArg (Points.map (EtaleSiteHom.φ f).hom) hua).trans hz

/-- Transport of a lifted point along an isomorphism of affine schemes étale over `S`. -/
private theorem affineEtaleChart_transport (X : AlgSpace.{u}) {S : Scheme.{u}}
    (p : (ofAlgSpace (AlgSpace.ofScheme.obj S)).toSchPseudofunctor ⟶
      (ofAlgSpace X).toSchPseudofunctor)
    (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    {c' c : MorphismProperty.CostructuredArrow (@Etale : MorphismProperty Scheme.{u}) ⊤ Scheme.Spec S}
    (ε : c' ≅ c) {Q : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor}
    (f : affineEtaleChart p hEt c ⟶ Q) (d : Scheme.Spec.obj c.left) :
    ∃ (f' : affineEtaleChart p hEt c' ⟶ Q) (d' : Scheme.Spec.obj c'.left),
      Points.map (EtaleSiteHom.φ f').hom (schemePoint _ d') =
        Points.map (EtaleSiteHom.φ f).hom (schemePoint _ d) := by
  have hinv : ε.inv.left ≫ ε.hom.left = 𝟙 _ := by
    exact congrArg (fun g => g.left) ε.inv_hom_id
  have hw : Scheme.Spec.map ε.hom.left ≫ c.hom = c'.hom := by
    simpa using ε.hom.w
  let σ : Scheme.Spec.obj c'.left ⟶ Scheme.Spec.obj c.left := Scheme.Spec.map ε.hom.left
  let σi : Scheme.Spec.obj c.left ⟶ Scheme.Spec.obj c'.left := Scheme.Spec.map ε.inv.left
  have hσ : σi ≫ σ = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, hinv, CategoryTheory.Functor.map_id]
  have hd : σ (σi d) = d := by
    rw [← Scheme.Hom.comp_apply, hσ]
    rfl
  obtain ⟨k, hk, -⟩ := etaleSite_overLift
    (W := affineEtaleChart p hEt c') (V := affineEtaleChart p hEt c)
    (U := (⟨AlgSpace.ofScheme.obj S, p, hEt⟩ :
      AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor))
    (etaleRestrictHom _ _
      ((schemeYoneda_morphism_isEtale_iff S _ c'.hom).1 (by have := c'.prop; infer_instance)))
    (etaleRestrictHom _ _
      ((schemeYoneda_morphism_isEtale_iff S _ c.hom).1 (by have := c.prop; infer_instance)))
    (AlgSpace.ofScheme.map σ) (by
      rw [etaleRestrictHom_φ, etaleRestrictHom_φ]
      apply ObjectProperty.hom_ext
      show (AlgSpace.ofScheme.map σ).hom ≫ yoneda.map c.hom = yoneda.map c'.hom
      rw [AlgSpace.ofScheme_map_hom, ← yoneda.map_comp]
      exact congrArg yoneda.map hw)
  refine ⟨k ≫ f, σi d, ?_⟩
  have hφ : (EtaleSiteHom.φ (k ≫ f)).hom = yoneda.map σ ≫ (EtaleSiteHom.φ f).hom := by
    change (EtaleSiteHom.φ k).hom ≫ (EtaleSiteHom.φ f).hom = _
    rw [hk, AlgSpace.ofScheme_map_hom]
  rw [hφ, pointsMap_comp, schemePoint_map, hd]

/-- For an algebraic space `X`, the étale site of scheme objects of `X` (with stored charts) has a
family of objects indexed by a type in universe `u` whose inclusion is cover-dense: every scheme
object is covered by the arrows into it that factor through a member of the family. -/
@[blueprint "small_chart_family"]
theorem schemeObjectSite_exists_small_coverDense_family (X : AlgSpace.{u}) :
    ∃ (ι : Type u) (A : ι → InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => B.object)),
      (inducedFunctor A).IsCoverDense (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) := by
  obtain ⟨S, a, ha⟩ := X.property.exists_etaleAtlas
  obtain ⟨hEt, hSurj⟩ := atlas_isRepresentable X a ha
  let p : (ofAlgSpace (AlgSpace.ofScheme.obj S)).toSchPseudofunctor ⟶
      (ofAlgSpace X).toSchPseudofunctor :=
    show StackInGroupoids.Hom (schemeStack S) (ofAlgSpace X) from ofPresheafHom a
  have hDM : IsDeligneMumford (ofAlgSpace X) := algebraicSpace_isDeligneMumford X
  let K := MorphismProperty.CostructuredArrow (@Etale : MorphismProperty Scheme.{u}) ⊤ Scheme.Spec S
  have : EssentiallySmall.{u} K :=
    essentiallySmall_costructuredArrow_Spec _ (fun _ _ f hf => by have := hf; infer_instance)
  let e := equivSmallModel.{u} K
  let A : SmallModel.{u} K → InducedCategory
      (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => B.object) :=
    fun i =>
      ({ object := affineEtaleChart p hEt (e.inverse.obj i)
         U := Scheme.Spec.obj (e.inverse.obj i).left
         chart := Iso.refl _ } : SchemeChartEtaleObjectData _)
  refine ⟨SmallModel.{u} K, A, ⟨fun B => ?_⟩⟩
  have hmem : (Sieve.coverByImage (inducedFunctor A) B).arrows ∈
      Precoverage.comap
        (inducedFunctor (fun B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor =>
          B.object))
        (etalePrecoverage (ofAlgSpace X).toSchPseudofunctor) B := by
    rw [Precoverage.mem_comap_iff]
    refine ⟨?_, fun x => ?_⟩
    · rintro W _ ⟨h, -⟩
      exact etaleSiteHom_isEtale (ofAlgSpace X) hDM _
    · obtain ⟨c, f, d, hfd⟩ := exists_affineEtaleChart_point_lift X p hEt hSurj B.object x
      obtain ⟨f', d', hf'⟩ := affineEtaleChart_transport X p hEt
        ((e.unitIso.app c).symm) f d
      let h : A (e.functor.obj c) ⟶ B := InducedCategory.homMk f'
      have hR : (Sieve.coverByImage (inducedFunctor A) B).arrows h :=
        ⟨{ obj := e.functor.obj c
           lift := 𝟙 _
           map := h
           fac := Category.id_comp h }⟩
      refine ⟨_, (inducedFunctor _).map h, Presieve.map.of hR, schemePoint _ d', ?_⟩
      exact hf'.trans hfd
  have hgen := Precoverage.generate_mem_toGrothendieck hmem
  rw [Sieve.generate_sieve] at hgen
  exact hgen

/-- For a morphism `c : X₁ ⟶ X₂` of algebraic spaces, every scheme object `B` of the étale site of
`X₁` receives a morphism `f : B' ⟶ B` from a scheme object `B'` whose points map onto the points
of `B`, together with a morphism of algebraic spaces `s` from `B'` to a scheme object `V` of the
étale site of `X₂` lying over `c` (the structure map of `V` after `s` is that of `B'` after `c`).
Construction: pull an étale atlas `S → X₂` back along the chart of `B` followed by `c`. -/
theorem exists_schemeChart_cover_over (X₁ X₂ : AlgSpace.{u}) (c : X₁ ⟶ X₂)
    (B : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor => A.object)) :
    ∃ (B' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor => A.object))
      (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object))
      (f : B' ⟶ B) (s : B'.object.V ⟶ V.object.V),
      s.hom ≫ homOfStrongTrans V.object.v = homOfStrongTrans B'.object.v ≫ c.hom ∧
      ∀ x : Points B.object.V.obj, ∃ y : Points B'.object.V.obj,
        Points.map (EtaleSiteHom.φ f.hom).hom y = x := by
  obtain ⟨S, a, ha⟩ := X₂.property.exists_etaleAtlas
  obtain ⟨hEt, -⟩ := atlas_isRepresentable X₂ a ha
  let p : (ofAlgSpace (AlgSpace.ofScheme.obj S)).toSchPseudofunctor ⟶
      (ofAlgSpace X₂).toSchPseudofunctor :=
    show StackInGroupoids.Hom (schemeStack S) (ofAlgSpace X₂) from ofPresheafHom a
  have hp : homOfStrongTrans p = a := by
    ext b x
    rfl
  let g : yoneda.obj B.U ⟶ X₂.obj := B.chart.inv.hom ≫ homOfStrongTrans B.object.v ≫ c.hom
  obtain ⟨Z, z, fst, hpb⟩ := ha.etale.1 g
  have hz : Etale z := ha.etale.2 g fst z hpb
  have hzs : Surjective z := ha.surjective.2 g fst z hpb
  have : IsIso B.chart.inv.hom :=
    Functor.map_isIso (ObjectProperty.ι _) B.chart.inv
  have hchart : EtaleAtlas B.chart.inv.hom := EtaleAtlas.of_isIso _
  let ψ : AlgSpace.ofScheme.obj Z ⟶ B.object.V := AlgSpace.ofScheme.map z ≫ B.chart.inv
  have hψhom : ψ.hom = yoneda.map z ≫ B.chart.inv.hom := by
    change (AlgSpace.ofScheme.map z).hom ≫ B.chart.inv.hom = _
    rw [AlgSpace.ofScheme_map_hom]
  have hψ : IsEtaleSpaceHom ψ := isEtaleSpaceHom_comp _ _
    ((schemeYoneda_morphism_isEtale_iff B.U Z z).1 hz)
    (isEtaleSpaceHom_of_etaleAtlas B.chart.inv hchart)
  let B' : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor :=
    { object := etaleRestrict B.object ψ hψ
      U := Z
      chart := Iso.refl _ }
  let V : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor :=
    { object := ⟨AlgSpace.ofScheme.obj S, p, hEt⟩
      U := S
      chart := Iso.refl _ }
  have hB' : homOfStrongTrans B'.object.v = ψ.hom ≫ homOfStrongTrans B.object.v := by
    have h2 := homOfStrongTrans_functorial.2.1
      (Pseudofunctor.ofPresheafMap ψ.hom) B.object.v
    have h3 : homOfStrongTrans (Pseudofunctor.ofPresheafMap ψ.hom) = ψ.hom := by
      ext s x
      rfl
    exact h2.trans (congrArg (· ≫ homOfStrongTrans B.object.v) h3)
  refine ⟨B', V, InducedCategory.homMk (etaleRestrictHom B.object ψ hψ),
    ObjectProperty.homMk fst, ?_, fun x => ?_⟩
  · change fst ≫ homOfStrongTrans p = _
    rw [hp, hpb.w, hB', hψhom]
    simp only [g, Category.assoc]
  · obtain ⟨y, hy⟩ := etaleAtlas_points_surjective B.chart.inv.hom hchart x
    obtain ⟨w, rfl⟩ := hzs.surj y
    refine ⟨schemePoint Z w, ?_⟩
    change Points.map ψ.hom (schemePoint Z w) = x
    rw [hψhom, pointsMap_comp, schemePoint_map]
    exact hy

end HodgeAtoms.Stack
