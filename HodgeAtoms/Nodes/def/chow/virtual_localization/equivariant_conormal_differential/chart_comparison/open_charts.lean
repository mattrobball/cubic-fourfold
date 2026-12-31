module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.chart_pairs
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etaleRealizationCoverCoversTop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_canonical_chart_arrow

/-!
# Charts over étale schemes over a chart, and the maps of chart schemes they induce
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

section SectionPairs

variable {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
  (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)

/-- The map of chart schemes of a section pair, composed with a morphism of target charts, is the
map of chart schemes of the postcomposed section pair. -/
theorem relativeChartMap_map (V : SchemeChartEtaleObjectData F.toSchPseudofunctor)
    {W W' : SchemeChartEtaleObjectData X.toSchPseudofunctor} (π : W'.object ⟶ W.object)
    (a : ((sectionPairFunctor i hX hF).obj W'.object).obj.obj (op V.object)) :
    relativeChartMap i hF hX V W (((sectionPairFunctor i hX hF).map π).hom.app (op V.object) a) =
      relativeChartMap i hF hX V W' a ≫ dmEtaleChartMap π := by
  apply yoneda.map_injective
  rw [Functor.map_comp, relativeChartMap_yonedaMap, relativeChartMap_yonedaMap]
  have h : yoneda.map (dmEtaleChartMap π) =
      W'.chart.inv.hom ≫ π.φ.hom ≫ W.chart.hom.hom := by
    rw [dmEtaleChartMap_def]
    exact congrArg (fun f => f.hom)
      (AlgSpace.ofScheme.map_preimage (W'.chart.inv ≫ π.φ ≫ W.chart.hom))
  have e : W'.chart.hom.hom ≫ W'.chart.inv.hom = 𝟙 _ :=
    congrArg (fun f => f.hom) W'.chart.hom_inv_id
  rw [h]
  have key : ∀ {C : Type (u + 1)} [Category.{u + 1} C] {P Q R M N K : C} (x : P ⟶ Q) (y : Q ⟶ R)
      (p : R ⟶ M) (z : R ⟶ N) (z' : N ⟶ R) (w : M ⟶ K), z ≫ z' = 𝟙 R →
      x ≫ (y ≫ p) ≫ w = (x ≫ y ≫ z) ≫ z' ≫ p ≫ w := by
    intro C _ P Q R M N K x y p z z' w hz
    simp [reassoc_of% hz]
  change V.chart.inv.hom ≫ (a.1.hom ≫ π.φ.hom) ≫ W.chart.hom.hom =
    (V.chart.inv.hom ≫ a.1.hom ≫ W'.chart.hom.hom) ≫ W'.chart.inv.hom ≫
      π.φ.hom ≫ W.chart.hom.hom
  exact key V.chart.inv.hom a.1.hom π.φ.hom W'.chart.hom.hom W'.chart.inv.hom W.chart.hom.hom e

/-- Restricting a section pair along a morphism of étale charts of the source composes its map of
chart schemes with the map of chart schemes of that morphism. -/
theorem relativeChartMap_restrict {V V' : SchemeChartEtaleObjectData F.toSchPseudofunctor}
    (v : V'.object ⟶ V.object) (W : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    (a : ((sectionPairFunctor i hX hF).obj W.object).obj.obj (op V.object)) :
    relativeChartMap i hF hX V' W
        (((sectionPairFunctor i hX hF).obj W.object).obj.map v.op a) =
      dmEtaleChartMap v ≫ relativeChartMap i hF hX V W a := by
  apply yoneda.map_injective
  rw [Functor.map_comp, relativeChartMap_yonedaMap, relativeChartMap_yonedaMap]
  have h : yoneda.map (dmEtaleChartMap v) =
      V'.chart.inv.hom ≫ v.φ.hom ≫ V.chart.hom.hom := by
    rw [dmEtaleChartMap_def]
    exact congrArg (fun f => f.hom)
      (AlgSpace.ofScheme.map_preimage (V'.chart.inv ≫ v.φ ≫ V.chart.hom))
  have e : V.chart.hom.hom ≫ V.chart.inv.hom = 𝟙 _ :=
    congrArg (fun f => f.hom) V.chart.hom_inv_id
  rw [h]
  change V'.chart.inv.hom ≫ (v.φ.hom ≫ a.1.hom) ≫ W.chart.hom.hom =
    (V'.chart.inv.hom ≫ v.φ.hom ≫ V.chart.hom.hom) ≫ V.chart.inv.hom ≫
      a.1.hom ≫ W.chart.hom.hom
  simp only [Category.assoc]
  exact (congrArg (fun m => V'.chart.inv.hom ≫ v.φ.hom ≫ m)
    (by rw [← Category.assoc V.chart.hom.hom, e, Category.id_comp] :
      a.1.hom ≫ W.chart.hom.hom =
        V.chart.hom.hom ≫ V.chart.inv.hom ≫ a.1.hom ≫ W.chart.hom.hom))

end SectionPairs

/-- An étale scheme over the scheme of a chart of `X` is again a chart, over the given one. A
section pair into the given chart whose map of chart schemes factors through it lifts to the new
chart, with the factorisation as its map of chart schemes. -/
theorem exists_dmChart_over {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (W : SchemeChartEtaleObjectData X.toSchPseudofunctor) {U' : Scheme.{u}} (h : U' ⟶ W.U)
    [Etale h] :
    ∃ (W' : SchemeChartEtaleObjectData X.toSchPseudofunctor) (π : W'.object ⟶ W.object)
      (e : W'.U ≅ U'), dmEtaleChartMap π = e.hom ≫ h ∧
      ∀ {F : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X) (hF : IsDeligneMumford F)
        (V : SchemeChartEtaleObjectData F.toSchPseudofunctor)
        (a : ((sectionPairFunctor i hX hF).obj W.object).obj.obj (op V.object))
        (t : V.U ⟶ U'), t ≫ h = relativeChartMap i hF hX V W a →
        ∃ a' : ((sectionPairFunctor i hX hF).obj W'.object).obj.obj (op V.object),
          ((sectionPairFunctor i hX hF).map π).hom.app (op V.object) a' = a ∧
            relativeChartMap i hF hX V W' a' = t ≫ e.inv := by
  let ψ : AlgSpace.ofScheme.obj U' ⟶ W.object.V := AlgSpace.ofScheme.map h ≫ W.chart.inv
  have hmap : IsRepresentableWith (HoldsViaSome @Etale)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map h) :
        (schemeStack U').toSchPseudofunctor.StrongTrans
          (schemeStack W.U).toSchPseudofunctor) :=
    (isEtaleSpaceHom_iff _).mp
      ((schemeYoneda_morphism_isEtale_iff W.U U' h).1 inferInstance)
  have hiso : IsEtaleSpaceHom W.chart.inv := by
    refine isEtaleSpaceHom_of_isPullback W.chart.inv (fun T t => ?_)
    refine ⟨yoneda.obj T, IsAlgebraicSpace.yoneda_obj T, t ≫ W.chart.hom.hom,
      yoneda.map (𝟙 T), ?_, ?_⟩
    · have e : W.chart.hom.hom ≫ W.chart.inv.hom = 𝟙 _ :=
        congrArg (fun f => f.hom) W.chart.hom_inv_id
      exact IsPullback.of_vert_isIso ⟨by rw [Category.assoc, e]; simp⟩
    · exact (holdsViaSome_etale_iff_scheme_etale_component (𝟙 T)).2
        (inferInstance : Etale (𝟙 T))
  let Q : AlgebraicSpaceEtaleObject (ofAlgSpace W.object.V).toSchPseudofunctor :=
    { V := AlgSpace.ofScheme.obj U'
      v := (HodgeAtoms.Stack.ofPresheafHom (yoneda.map h)).vcomp
        (HodgeAtoms.Stack.ofPresheafHom W.chart.inv.hom)
      isEtale := compositionRepresentableEtale _ _ hmap
        ((isEtaleSpaceHom_iff _).mp hiso) }
  let W' : SchemeChartEtaleObjectData X.toSchPseudofunctor :=
    { object := sliceChartObj W.object Q
      U := U'
      chart := Iso.refl _ }
  let π : W'.object ⟶ W.object := sliceChartArrow hX W.object Q
  have hπ : π.φ = ψ := rfl
  refine ⟨W', π, Iso.refl _, ?_, ?_⟩
  · rw [dmEtaleChartMap_def, Iso.refl_hom, Category.id_comp]
    apply AlgSpace.ofScheme.map_injective
    rw [AlgSpace.ofScheme.map_preimage]
    change 𝟙 _ ≫ (AlgSpace.ofScheme.map h ≫ W.chart.inv) ≫ W.chart.hom = _
    rw [Category.id_comp, Category.assoc, W.chart.inv_hom_id, Category.comp_id]
  · intro F i hF V a t ht
    have hrc : ∀ (Z : SchemeChartEtaleObjectData X.toSchPseudofunctor)
        (p : ((sectionPairFunctor i hX hF).obj Z.object).obj.obj (op V.object)),
        AlgSpace.ofScheme.map (relativeChartMap i hF hX V Z p) =
          V.chart.inv ≫ p.1 ≫ Z.chart.hom :=
      fun Z p => ObjectProperty.hom_ext _ (relativeChartMap_yonedaMap i hF hX V Z p)
    have ha : (V.chart.hom ≫ AlgSpace.ofScheme.map t) ≫ π.φ = a.1 := by
      have h1 : AlgSpace.ofScheme.map t ≫ AlgSpace.ofScheme.map h =
          V.chart.inv ≫ a.1 ≫ W.chart.hom := by
        rw [← Functor.map_comp, ht]
        exact hrc W a
      rw [hπ]
      change (V.chart.hom ≫ AlgSpace.ofScheme.map t) ≫
        AlgSpace.ofScheme.map h ≫ W.chart.inv = a.1
      rw [Category.assoc, reassoc_of% h1]
      simp
    obtain ⟨q, ⟨hq1, hq2⟩, -⟩ := sectionPair_uniqueLift i hX hF π V.object a
      (V.chart.hom ≫ AlgSpace.ofScheme.map t) ha
    refine ⟨q, hq2, ?_⟩
    apply AlgSpace.ofScheme.map_injective
    rw [hrc W' q, hq1, Iso.refl_inv, Category.comp_id]
    change V.chart.inv ≫ (V.chart.hom ≫ AlgSpace.ofScheme.map t) ≫ 𝟙 _ = _
    rw [Category.comp_id, V.chart.inv_hom_id_assoc]

/-- The map of chart schemes of a composite is the composite of the maps of chart schemes. -/
theorem dmEtaleChartMap_comp {Z : StackInGroupoids.{u}}
    {B C D : SchemeChartEtaleObjectData Z.toSchPseudofunctor}
    (x : B.object ⟶ C.object) (y : C.object ⟶ D.object) :
    dmEtaleChartMap (x ≫ y) = dmEtaleChartMap x ≫ dmEtaleChartMap y := by
  apply AlgSpace.ofScheme.map_injective
  rw [Functor.map_comp, dmEtaleChartMap_def, dmEtaleChartMap_def, dmEtaleChartMap_def,
    AlgSpace.ofScheme.map_preimage, AlgSpace.ofScheme.map_preimage,
    AlgSpace.ofScheme.map_preimage]
  change B.chart.inv ≫ (x.φ ≫ y.φ) ≫ D.chart.hom = _
  simp

/-- On the étale site of a chart, the étale schemes whose map to a given one factors through a
member of an open cover of its scheme form a covering sieve. -/
theorem exists_dmSite_sieve_of_openCover {A : AlgSpace.{u}}
    (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor)
      (fun B : SchemeChartEtaleObjectData (ofAlgSpace A).toSchPseudofunctor => B.object))
    (𝒰 : T.U.OpenCover.{u}) :
    ∃ S ∈ schemeObjectSite (ofAlgSpace A).toSchPseudofunctor T,
      ∀ ⦃T' : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor)
          (fun B : SchemeChartEtaleObjectData (ofAlgSpace A).toSchPseudofunctor => B.object)⦄
        (g : T' ⟶ T), S g → ∃ (j : 𝒰.I₀) (k : T'.U ⟶ 𝒰.X j),
          k ≫ 𝒰.f j = dmEtaleChartMap (Z := ofAlgSpace A) (W := T) (W' := T') g.hom := by
  have hiso : ∀ {B C : AlgSpace.{u}} (e : B ≅ C), IsEtaleSpaceHom e.hom := by
    intro B C e
    refine isEtaleSpaceHom_of_isPullback e.hom (fun T t => ?_)
    refine ⟨yoneda.obj T, IsAlgebraicSpace.yoneda_obj T, t ≫ e.inv.hom,
      yoneda.map (𝟙 T), ?_, ?_⟩
    · have h : e.inv.hom ≫ e.hom.hom = 𝟙 _ := congrArg (fun f => f.hom) e.inv_hom_id
      exact IsPullback.of_vert_isIso ⟨by rw [Category.assoc, h]; simp⟩
    · exact (holdsViaSome_etale_iff_scheme_etale_component (𝟙 T)).2
        (inferInstance : Etale (𝟙 T))
  have htoX : IsRepresentableWith (HoldsViaSome @Etale) T.toX := by
    have h1 : IsRepresentableWith (HoldsViaSome @Etale)
        (HodgeAtoms.Stack.ofPresheafHom T.chart.inv.hom) :=
      (isEtaleSpaceHom_iff _).mp (hiso T.chart.symm)
    exact compositionRepresentableEtale _ _ h1 T.object.isEtale
  let Wi : 𝒰.I₀ → InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor)
      (fun B : SchemeChartEtaleObjectData (ofAlgSpace A).toSchPseudofunctor => B.object) := fun i =>
    { object := { V := AlgSpace.ofScheme.obj (𝒰.X i)
                  v := (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝒰.f i))).vcomp T.toX
                  isEtale := compositionRepresentableEtale _ _
                   ((isEtaleSpaceHom_iff _).mp
                     ((schemeYoneda_morphism_isEtale_iff T.U (𝒰.X i) (𝒰.f i)).1
                       inferInstance)) htoX }
      U := 𝒰.X i
      chart := Iso.refl _ }
  let ai : ∀ i, Wi i ⟶ T := fun i => InducedCategory.homMk
    (EtaleSiteHom.ofComponents (AlgSpace.ofScheme.map (𝒰.f i) ≫ T.chart.inv)
      (fun _ _ => Iso.refl _) (by intros; exact Subsingleton.elim _ _))
  have hpre : ∀ i, AlgSpace.ofScheme.preimage
      ((Wi i).chart.inv ≫ (ai i).hom.φ ≫ T.chart.hom) =
        (show (Wi i).U = 𝒰.X i from rfl) ▸ (𝒰.f i) := by
    intro i
    have e1 : (Wi i).chart.inv ≫ (ai i).hom.φ ≫ T.chart.hom =
        AlgSpace.ofScheme.map (𝒰.f i) := by
      show (𝟙 _) ≫ (AlgSpace.ofScheme.map (𝒰.f i) ≫ T.chart.inv) ≫ T.chart.hom = _
      simp [Category.assoc]
    rw [e1]
    show AlgSpace.ofScheme.preimage (AlgSpace.ofScheme.map (𝒰.f i)) = 𝒰.f i
    apply AlgSpace.ofScheme.map_injective
    rw [AlgSpace.ofScheme.map_preimage]
  have hcover := etaleRealizationCover_coversTop A T 𝒰 Wi ai (fun i => rfl) hpre
  have hmem := hcover (Over.mk (𝟙 T))
  rw [GrothendieckTopology.mem_over_iff] at hmem
  refine ⟨_, hmem, fun T' g hg => ?_⟩
  rw [Sieve.overEquiv_iff, Sieve.mem_ofObjects_iff] at hg
  obtain ⟨p, ⟨hp⟩⟩ := hg
  have hg' : g = (hp.left ≫ p.2.2.left) ≫ ai p.1 := by
    have h1 := Over.w hp
    have h2 := Over.w p.2.2
    change p.2.2.left ≫ ai p.1 = p.2.1.hom at h2
    change hp.left ≫ p.2.1.hom = g ≫ 𝟙 T at h1
    rw [Category.comp_id, ← h2, ← Category.assoc] at h1
    exact h1.symm
  refine ⟨p.1, dmEtaleChartMap (Z := ofAlgSpace A) (W := Wi p.1) (W' := T')
    (hp.left ≫ p.2.2.left).hom, ?_⟩
  have hf : dmEtaleChartMap (Z := ofAlgSpace A) (W := T) (W' := Wi p.1) (ai p.1).hom =
      𝒰.f p.1 := by
    rw [dmEtaleChartMap_def]
    exact hpre p.1
  rw [← hf]
  refine (dmEtaleChartMap_comp (Z := ofAlgSpace A) _ _).symm.trans ?_
  exact congrArg (fun m => dmEtaleChartMap (Z := ofAlgSpace A) (W := T) (W' := T') m.hom)
    hg'.symm

end HodgeAtoms
