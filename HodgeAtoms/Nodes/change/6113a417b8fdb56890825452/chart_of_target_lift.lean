module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.RelativeDifferentialChart
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.small_chart_family
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_preserves_sums_space_rep_chart_pair
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.spaceRepChartEtaPublic
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.true_comp
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.algebraic_space_hom_representable

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
  {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}

local notation "RelativeChart" => RelativeDifferentialChart (f := f) (hX := hX) (hY := hY)

private noncomputable def spaceRepFst {A : AlgSpace.{u}} {G : SchPseudofunctor.{u}}
    {f : (ofAlgSpace A).toSchPseudofunctor.StrongTrans G} {T : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep f t) :
    R.space ⟶ A.obj where
  app b := TypeCat.ofHom fun x =>
    Pseudofunctor.ofPresheaf.objEquiv (P := A.obj) b
      ((R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst
  naturality b b' w := by
    ext x
    exact (Pseudofunctor.ofPresheaf.eq_of_hom (P := A.obj)
      ((R.naturality w).hom.app (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst).trans
      (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := A.obj) w.toLoc _)

private noncomputable def spaceRepFstIso {A : AlgSpace.{u}} {G : SchPseudofunctor.{u}}
    {f : (ofAlgSpace A).toSchPseudofunctor.StrongTrans G} {T : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep f t) :
    R.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t ≅
      HodgeAtoms.Stack.ofPresheafHom (spaceRepFst R) := by
  have thin (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x y : (ofAlgSpace A).toSchPseudofunctor.obj b) (k l : x ⟶ y) : k = l := by
    let x' : ULift.{u + 1} (Discrete (A.obj.obj b.as)) := x
    let y' : ULift.{u + 1} (Discrete (A.obj.obj b.as)) := y
    exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
  let v := R.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t
  let w := HodgeAtoms.Stack.ofPresheafHom (spaceRepFst R)
  have component (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj b) :
      (v.app b).toFunctor.obj x = (w.app b).toFunctor.obj x := rfl
  exact Pseudofunctor.StrongTrans.isoMk
    (fun b => Cat.Hom.isoMk (NatIso.ofComponents (fun x => eqToIso (component b x))
      (by intros; exact thin b _ _ _ _)))
    (by intros; ext x; exact thin _ _ _ _ _)

private theorem spaceRepFst_pointOf {A : AlgSpace.{u}} {G : SchPseudofunctor.{u}}
    {f : (ofAlgSpace A).toSchPseudofunctor.StrongTrans G} {T : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep f t)
    {b : Scheme.{u}ᵒᵖ}
    (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    (spaceRepFst R).app b (R.pointOf c) =
      Pseudofunctor.ofPresheaf.objEquiv (P := A.obj) b c.fst := by
  have eq_of_hom_algSpaceFibre {d : Scheme.{u}ᵒᵖ}
      {p q : (ofAlgSpace A).toSchPseudofunctor.obj ⟨d⟩} (m : p ⟶ q) : p = q := by
    apply ULift.ext
    apply Discrete.ext
    exact Discrete.eq_of_hom m
  obtain ⟨e⟩ := (R.pointOf_eq_iff (c := R.objOf (R.pointOf c)) (d := c)).1
    (by rw [R.pointOf_objOf])
  have hfst : (R.objOf (R.pointOf c)).fst = c.fst := eq_of_hom_algSpaceFibre e.hom.fst
  have h1 : (spaceRepFst R).app b (R.pointOf c) =
      Pseudofunctor.ofPresheaf.objEquiv (P := A.obj) b (R.objOf (R.pointOf c)).fst := rfl
  rw [h1, hfst]

end HodgeAtoms.Stack
end

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

variable {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
  {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}

local notation "RelativeChart" => RelativeDifferentialChart (f := f) (hX := hX) (hY := hY)

/-- A target-chart lift gives a relative chart over the point for any morphism to a
Deligne–Mumford stack. -/
theorem relativeChart_of_target_lift_unrestricted
    (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y)
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (K : Scheme.{u}) (hK : IsSpecOfField K)
    (x₀ : yoneda.obj K ⟶ W.V.obj)
    (W₀ : Scheme.{u}) (haff : IsAffine W₀)
    (w : (schemeStack W₀).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
    (hw : IsRepresentableWith (HoldsViaSome @Etale) w)
    (s : (yoneda.obj W₀).obj (op K))
    (hi : Nonempty ((((Pseudofunctor.StrongTrans.vcomp
            (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom x₀) W.v) f).app ⟨op K⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 K)))) ≅
        ((w.app ⟨op K⟩).toFunctor.obj (ULift.up (Discrete.mk s))))) :
    ∃ (c : RelativeChart) (_ : IsAffine c.target.U) (g : c.source.object ⟶ W)
      (y : Points (AlgSpace.ofScheme.obj c.source.U).obj),
      Points.map (EtaleSiteHom.φ g).hom (Points.map c.source.chart.inv.hom y) =
        Points.mk ⟨K, hK, x₀.app (op K) (𝟙 K)⟩ := by
  classical
  let f' : (ofAlgSpace W.V).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor := W.v.vcomp f
  have hf' : IsRepresentableWith (fun _ _ _ => True) f' :=
    algebraicSpaceHom_isRepresentable hY.isAlgebraicStack W.V f'
  let R : SpaceRep f' w := (hf'.2.2 W₀ w).choose
  let A : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
  have hX' : IsDeligneMumford (ofAlgSpace W.V) := algebraicSpace_isDeligneMumford W.V
  let Q0 : AlgebraicSpaceEtaleObject (ofAlgSpace W.V).toSchPseudofunctor :=
    ⟨A, R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst f' w),
      R.firstProjection_isRepresentableWith W.isEtale.1 hw⟩
  let Q : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    ⟨A, Q0.v.vcomp W.v, compositionRepresentableEtale Q0.v W.v Q0.isEtale W.isEtale⟩
  obtain ⟨V, a, ha⟩ := R.isAlgebraicSpace.exists_etaleAtlas
  have hAtlas : IsRepresentableWith (HoldsViaSome @Etale)
      (show StackInGroupoids.Hom (schemeStack V) (ofAlgSpace A) from ofPresheafHom a) :=
    (atlas_isRepresentable_public A a ha).1
  let ψ : AlgSpace.ofScheme.obj V ⟶ A := ObjectProperty.homMk a
  have hψ : IsEtaleSpaceHom ψ := (isEtaleSpaceHom_iff ψ).2 hAtlas
  let src : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := etaleRestrict Q ψ hψ
  let srcChart : SchemeChartEtaleObjectData X.toSchPseudofunctor :=
    ⟨src, V, Iso.refl _⟩
  let tgtObj : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj W₀, w, hw⟩
  let tgt : SchemeChartEtaleObjectData Y.toSchPseudofunctor :=
    ⟨tgtObj, W₀, Iso.refl _⟩
  let eta : @Iso ((ofAlgSpace Q0.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (ofAlgSpace Q0.V).toSchPseudofunctor) (G := Y.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom R.toBase) w)
      (Pseudofunctor.StrongTrans.vcomp Q0.v f') :=
    spaceRepChartEta_public f' w hw R
  let eta' : @Iso ((ofAlgSpace Q.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (ofAlgSpace Q.V).toSchPseudofunctor) (G := Y.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom R.toBase) w)
      (Pseudofunctor.StrongTrans.vcomp Q.v f) := by
    have hAssoc : @Iso ((ofAlgSpace Q0.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.homCategory
          (F := (ofAlgSpace Q0.V).toSchPseudofunctor) (G := Y.toSchPseudofunctor))
        (Q0.v.vcomp f') ((Q0.v.vcomp W.v).vcomp f) := by
      dsimp [f']
      let v1 : (ofAlgSpace Q0.V).toSchPseudofunctor ⟶ (ofAlgSpace W.V).toSchPseudofunctor := Q0.v
      let v2 : (ofAlgSpace W.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor := W.v
      let v3 : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := f
      exact (Bicategory.associator v1 v2 v3).symm
    exact eta.trans hAssoc
  let sq : (sectionPairPresheaf f tgtObj hY hX).obj (op Q) :=
    ⟨ObjectProperty.homMk R.toBase, eta'⟩
  let sq' : (sectionPairPresheaf f tgtObj hY hX).obj (op src) :=
    (sectionPairPresheaf f tgtObj hY hX).map (etaleRestrictHom Q ψ hψ).op sq
  let c : RelativeChart := ⟨srcChart, tgt, sq'⟩
  let gQ : Q ⟶ W :=
    { φ := ObjectProperty.homMk (spaceRepFst R)
      iso := Bicategory.whiskerRightIso (spaceRepFstIso R) W.v }
  let g : src ⟶ W := etaleRestrictHom Q ψ hψ ≫ gQ
  let c0 : CategoricalPullback (f'.app ⟨op K⟩).toFunctor (w.app ⟨op K⟩).toFunctor :=
    ⟨ULift.up (Discrete.mk (x₀.app (op K) (𝟙 K))),
     ULift.up (Discrete.mk s),
     hi.some⟩
  let pR : Points R.space := Points.mk ⟨K, hK, R.pointOf c0⟩
  obtain ⟨y0, hy0⟩ := etaleAtlas_points_surjective a ha pR
  let y : Points (AlgSpace.ofScheme.obj V).obj := schemePoint V y0
  refine ⟨c, haff, g, y, ?_⟩
  have hchart : c.source.chart.inv.hom = 𝟙 ((AlgSpace.ofScheme.obj V).obj) := rfl
  rw [hchart, pointsMap_id]
  have hφ : (EtaleSiteHom.φ g).hom = a ≫ spaceRepFst R := by
    rw [show g = etaleRestrictHom Q ψ hψ ≫ gQ from rfl, EtaleSiteHom.comp_φ,
      etaleRestrictHom_φ]
    rfl
  rw [hφ]
  have hcomp : Points.map (a ≫ spaceRepFst R) y =
      Points.map (spaceRepFst R) (Points.map a y) :=
    pointsMap_comp a (spaceRepFst R) y
  erw [hcomp]
  have hy0' : Points.map a y = pR := hy0
  rw [hy0']
  change Points.map (spaceRepFst R) (Points.mk ⟨K, hK, R.pointOf c0⟩) = _
  rw [Points.map_mk, spaceRepFst_pointOf]
  rfl


/-- Assembling a relative differential chart with affine target over a point: given the stack
morphism `f : X → Y` representable by algebraic spaces, `X` and `Y` Deligne–Mumford, an object
`W` of the small étale site of `X`, a field spectrum `K` with a `K`-point of the algebraic
space of `W`, and an affine étale target chart `w : h_{W₀} ⟶ Y` whose fibre over a `K`-point
`s` of `W₀` is identified with the `f ∘ v_W`-fibre over the given point, there are a relative
differential chart `c` with affine target, an arrow `g : c.source.object ⟶ W` of the small
étale site, and a point `y` of the source scheme mapping to the given point of `W`. -/
@[blueprint "stack_relative_differential_affine_cover.chart_of_target_lift"]
theorem relativeChart_of_target_lift
    (hf : IsRepresentableWith (fun _ _ _ => True) f) (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y)
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (K : Scheme.{u}) (hK : IsSpecOfField K)
    (x₀ : yoneda.obj K ⟶ W.V.obj)
    (W₀ : Scheme.{u}) (haff : IsAffine W₀)
    (w : (schemeStack W₀).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
    (hw : IsRepresentableWith (HoldsViaSome @Etale) w)
    (s : (yoneda.obj W₀).obj (op K))
    (hi : Nonempty ((((Pseudofunctor.StrongTrans.vcomp
            (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom x₀) W.v) f).app ⟨op K⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 K)))) ≅
        ((w.app ⟨op K⟩).toFunctor.obj (ULift.up (Discrete.mk s))))) :
    ∃ (c : RelativeChart) (_ : IsAffine c.target.U) (g : c.source.object ⟶ W)
      (y : Points (AlgSpace.ofScheme.obj c.source.U).obj),
      Points.map (EtaleSiteHom.φ g).hom (Points.map c.source.chart.inv.hom y) =
        Points.mk ⟨K, hK, x₀.app (op K) (𝟙 K)⟩ := by
  exact relativeChart_of_target_lift_unrestricted hX hY W K hK x₀ W₀ haff w hw s hi

end HodgeAtoms.Stack
