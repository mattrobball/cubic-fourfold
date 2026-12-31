module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_maps
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.scheme_charts_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- An affine étale scheme chart of `X` whose composite to the base `S` factors through an
affine open immersion `Spec R ⟶ S`. -/
structure AffineBaseChart {S : Scheme.{u}} {X : StackInGroupoids.{u}}
    (toBaseX : StackInGroupoids.Hom X (schemeStack S)) where
  R : CommRingCat.{u}
  jS : Spec R ⟶ S
  hjS : IsOpenImmersion jS
  W : SchemeChartEtaleObjectData X.toSchPseudofunctor
  hAff : IsAffine W.U
  ov : W.U.Over (Spec R)
  hS : (W.U ↘ Spec R) ≫ jS = schemeChartToBase W toBaseX

/-- Every point of a presheaf with an étale atlas `a : h_T ⟶ F` lifts to a point of a member of any
open cover of `T`. -/
private theorem exists_openCover_point_lift {F : SchemePresheaf.{u}} {T : Scheme.{u}}
    {a : yoneda.obj T ⟶ F} (ha : EtaleAtlas a) {I : Type*} {U : I → Scheme.{u}} (ι : ∀ p, U p ⟶ T)
    [∀ p, IsOpenImmersion (ι p)] (hcov : ∀ t : T, ∃ (p : I) (x : U p), ι p x = t) (x : Points F) :
    ∃ (p : I) (y : Points (yoneda.obj (U p))), Points.map (yoneda.map (ι p) ≫ a) y = x := by
  obtain ⟨i, y, hy⟩ := exists_affineCover_point_lift ha x
  induction y using Points.ind with
  | _ b =>
  obtain ⟨K, hK, k⟩ := b
  obtain ⟨L, hL, ⟨e⟩⟩ := id hK
  let : Field L := hL.toField
  obtain ⟨s₀⟩ : Nonempty (Spec L) := inferInstanceAs (Nonempty (PrimeSpectrum L))
  have hL₁ : Subsingleton (Spec L) := inferInstanceAs (Subsingleton (PrimeSpectrum L))
  have hsub : ∀ s t : K, s = t := fun s t =>
    (Scheme.homeoOfIso e).injective (hL₁.elim _ _)
  let g : K ⟶ T := (show K ⟶ T.affineCover.X i from k) ≫ T.affineCover.f i
  obtain ⟨p, t, ht⟩ := hcov (g (e.inv s₀))
  have hrange : Set.range g ⊆ Set.range (ι p) := by
    rintro _ ⟨l, rfl⟩
    exact ⟨t, ht.trans (congrArg g (hsub _ _))⟩
  refine ⟨p, Points.mk ⟨K, hK, IsOpenImmersion.lift (ι p) g hrange⟩, ?_⟩
  rw [← hy, Points.map_mk, Points.map_mk]
  have h : (yoneda.map (ι p) ≫ a).app (op K) (IsOpenImmersion.lift (ι p) g hrange) =
      (yoneda.map (T.affineCover.f i) ≫ a).app (op K) k :=
    congrArg (fun m : K ⟶ T => a.app (op K) m) (IsOpenImmersion.lift_fac (ι p) g hrange)
  exact congrArg (fun m => Points.mk ⟨K, hK, m⟩) h

/-- The scheme chart given by a map `a` from `h_T` to the space of an étale object `Z`. -/
private abbrev chartOf {X : StackInGroupoids.{u}} (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (T : Scheme.{u}) (a : yoneda.obj T ⟶ Z.V.obj)
    (h : IsRepresentableWith (HoldsViaSome @Etale)
      (Pseudofunctor.StrongTrans.vcomp (CategoryTheory.Pseudofunctor.ofPresheafMap a) Z.v)) :
    SchemeChartEtaleObjectData X.toSchPseudofunctor :=
  { object := ⟨AlgSpace.ofScheme.obj T,
      Pseudofunctor.StrongTrans.vcomp (CategoryTheory.Pseudofunctor.ofPresheafMap a) Z.v, h⟩
    U := T
    chart := Iso.refl _ }

/-- The map to the base of a chart restricted along `g : U ⟶ T` is the composite with `g`. -/
private theorem schemeChartToBase_chartOf_comp {S : Scheme.{u}} {X : StackInGroupoids.{u}}
    (toBaseX : StackInGroupoids.Hom X (schemeStack S))
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) {U T : Scheme.{u}} (g : U ⟶ T)
    (a : yoneda.obj T ⟶ Z.V.obj) (h h') :
    schemeChartToBase (chartOf Z U (yoneda.map g ≫ a) h') toBaseX =
      g ≫ schemeChartToBase (chartOf Z T a h) toBaseX := by
  apply yoneda.map_injective
  rw [Functor.map_comp]
  unfold schemeChartToBase
  rw [Functor.map_preimage, Functor.map_preimage]
  ext K x
  rfl

/-- A chart given by an affine scheme `U` whose map to the base has image in the image of an open
immersion from an affine scheme is an affine base chart. -/
private theorem exists_affineBaseChart_of_range {S : Scheme.{u}} {X : StackInGroupoids.{u}}
    (toBaseX : StackInGroupoids.Hom X (schemeStack S))
    (W : SchemeChartEtaleObjectData X.toSchPseudofunctor) (hU : IsAffine W.U) (R : CommRingCat.{u})
    (jS : Spec R ⟶ S) [hjS : IsOpenImmersion jS]
    (hr : Set.range (schemeChartToBase W toBaseX) ⊆ Set.range jS) :
    ∃ α : AffineBaseChart toBaseX, α.W.object = W.object :=
  ⟨{ R := R
     jS := jS
     hjS := hjS
     W := W
     hAff := hU
     ov := ⟨IsOpenImmersion.lift jS (schemeChartToBase W toBaseX) hr⟩
     hS := IsOpenImmersion.lift_fac jS (schemeChartToBase W toBaseX) hr }, rfl⟩

/-- Affine scheme charts factoring through affine opens of `S` cover the small étale site of `X`. -/
theorem affineBaseCharts_coversTop {S : Scheme.{u}} {X : StackInGroupoids.{u}}
    (toBaseX : StackInGroupoids.Hom X (schemeStack S)) :
    (etaleTopology X.toSchPseudofunctor).CoversTop
      (fun α : AffineBaseChart toBaseX => α.W.object) := by
  intro Z
  obtain ⟨T, a, ha⟩ := Z.V.property.exists_etaleAtlas
  have hT : IsRepresentableWith (HoldsViaSome @Etale)
      (Pseudofunctor.StrongTrans.vcomp (CategoryTheory.Pseudofunctor.ofPresheafMap a) Z.v) :=
    compositionRepresentableEtale (CategoryTheory.Pseudofunctor.ofPresheafMap a) Z.v
      (isRepresentableEtale_of_presheaf a ha.etale) Z.isEtale
  let fT : T ⟶ S := schemeChartToBase (chartOf Z T a hT) toBaseX
  let V : S.affineOpenCover.I₀ → T.Opens := fun k => fT ⁻¹ᵁ (S.affineOpenCover.f k).opensRange
  let Idx := Σ k : S.affineOpenCover.I₀, (V k).toScheme.affineCover.I₀
  let U : Idx → Scheme.{u} := fun p => (V p.1).toScheme.affineCover.X p.2
  let ι : ∀ p : Idx, U p ⟶ T := fun p => (V p.1).toScheme.affineCover.f p.2 ≫ (V p.1).ι
  haveI hι : ∀ p : Idx, IsOpenImmersion (ι p) := fun p => inferInstance
  have hcov : ∀ t : T, ∃ (p : Idx) (x : U p), ι p x = t := by
    intro t
    have hk := S.affineOpenCover.covers (fT t)
    obtain ⟨x, hx⟩ := (V (S.affineOpenCover.idx (fT t))).toScheme.affineCover.exists_eq ⟨t, hk⟩
    obtain ⟨x, hx⟩ := hx
    exact ⟨⟨_, _⟩, x, by
      change (V _).ι (((V _).toScheme.affineCover.f _) x) = t
      rw [hx]
      rfl⟩
  have hpre : ∀ p : Idx, MorphismProperty.presheaf @Etale (yoneda.map (ι p) ≫ a) := fun p => by
    have hc : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      ⟨fun _ _ hf hg => by
        have := hf
        have := hg
        infer_instance⟩
    have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (P := @Etale.{u}) (F := yoneda)
    exact MorphismProperty.comp_mem _ _ _
      (MorphismProperty.relative_map (P := @Etale) (F := yoneda) inferInstance) ha.etale
  let φ : ∀ p : Idx, AlgSpace.ofScheme.obj (U p) ⟶ Z.V := fun p =>
    ObjectProperty.homMk (yoneda.map (ι p) ≫ a)
  have hφ : ∀ p : Idx, IsEtaleSpaceHom (φ p) := fun p =>
    (isEtaleSpaceHom_iff _).2 (isRepresentableEtale_of_presheaf _ (hpre p))
  have hU : ∀ p : Idx, IsRepresentableWith (HoldsViaSome @Etale)
      (Pseudofunctor.StrongTrans.vcomp
        (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map (ι p) ≫ a)) Z.v) := fun p =>
    compositionRepresentableEtale
      (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map (ι p) ≫ a)) Z.v
      ((isEtaleSpaceHom_iff _).1 (hφ p)) Z.isEtale
  let Y : Idx → AlgebraicSpaceEtaleObject X.toSchPseudofunctor := fun p =>
    (chartOf Z (U p) (yoneda.map (ι p) ≫ a) (hU p)).object
  let g : ∀ p : Idx, Y p ⟶ Z := fun p => (⟨φ p, Iso.refl _⟩ : EtaleSiteHom (Y p) Z)
  have hR : Presieve.ofArrows Y g ∈ (etalePrecoverage X.toSchPseudofunctor) Z := by
    refine ⟨?_, fun x => ?_⟩
    · rintro _ _ ⟨p⟩
      exact hφ p
    · obtain ⟨p, y, hy⟩ := exists_openCover_point_lift ha ι hcov x
      exact ⟨Y p, g p, ⟨p⟩, y, hy⟩
  have hChart : ∀ p : Idx, ∃ α : AffineBaseChart toBaseX, α.W.object = Y p := fun p => by
    refine exists_affineBaseChart_of_range toBaseX
      (chartOf Z (U p) (yoneda.map (ι p) ≫ a) (hU p)) (inferInstanceAs (IsAffine (U p)))
      (S.affineOpenCover.X p.1) (S.affineOpenCover.f p.1) ?_
    rw [schemeChartToBase_chartOf_comp toBaseX Z (ι p) a hT (hU p)]
    rintro _ ⟨x, rfl⟩
    exact ((V p.1).toScheme.affineCover.f p.2 x).2
  refine (etaleTopology X.toSchPseudofunctor).superset_covering ?_
    (Precoverage.generate_mem_toGrothendieck hR)
  rintro W' h ⟨Y', k, m, hm, rfl⟩
  obtain ⟨p⟩ := hm
  obtain ⟨α, hα⟩ := hChart p
  exact ⟨α, ⟨k ≫ eqToHom hα.symm⟩⟩

end HodgeAtoms
