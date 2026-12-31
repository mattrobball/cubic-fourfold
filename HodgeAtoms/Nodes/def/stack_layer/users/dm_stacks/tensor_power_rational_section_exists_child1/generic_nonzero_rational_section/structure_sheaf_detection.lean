module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_object_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.dense_open_chart_reduced
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.dense_open_scalar_unit
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.integral_affine_open_of_reduced_etale_chart
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations
import StacksFrontier.AlgebraicGeometry.Stacks.FlatFppfRinged
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.CycleCapRuleDetermination

/-!
# Equality of structure-sheaf sections detected on integral affine charts

Step 1 of assessment #545 for `generic_nonzero_rational_section`. Contraposition: a nonzero
difference restricts nonzero to some affine scheme chart covering Q, becomes a unit on a nonempty
open of that reduced chart, and stays a unit on a nonempty integral affine open inside it.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Separatedness for a sheaf of commutative rings: a nonzero section stays nonzero after
restriction along some arrow of a covering family. -/
private theorem exists_map_ne_zero_of_cover.{a, b, w} {C : Type b} [Category.{a, b} C]
    {J : GrothendieckTopology C} {F : Cᵒᵖ ⥤ CommRingCat.{w}}
    [J.HasSheafCompose (forget CommRingCat.{w})] (hF : Presheaf.IsSheaf J F)
    {S : C} {I : Type*} {X : I → C} (f : ∀ i, X i ⟶ S) (hf : Sieve.ofArrows X f ∈ J S)
    {z : F.obj (op S)} (hz : z ≠ 0) :
    ∃ i, (F.map (f i).op).hom z ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hz
  have hsep := hF.isSeparated
  refine hsep S (Sieve.ofArrows X f) hf z 0 ?_
  intro Y φ hφ
  obtain ⟨i, ψ, hψ⟩ := (Sieve.mem_ofArrows_iff X f φ).1 hφ
  show (F.map φ.op).hom z = (F.map φ.op).hom 0
  rw [hψ]
  simp only [op_comp, Functor.map_comp, CommRingCat.hom_comp, RingHom.comp_apply, hall i,
    RingHom.map_zero]

/-- The sheafified structure ring at a nonempty scheme chart is nontrivial, via the
sheafification isomorphism and evaluation of global functions. -/
theorem nontrivial_structureSheaf_obj_public {B : Scheme.{u}} (X : StackOver B)
    (hX : IntegralSubstack.IntegralClosedSubstack X) {W : Scheme.{u}} [Nonempty W]
    (t : StackInGroupoids.Hom (schemeStack W) X.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t) :
    Nontrivial (((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
      (structurePresheaf X.X.toSchPseudofunctor)).obj.obj
        (op (⟨AlgSpace.ofScheme.obj W, t, ht⟩ :
          AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))) := by
  have hF : Presheaf.IsSheaf (etaleTopology X.X.toSchPseudofunctor)
      (structurePresheaf X.X.toSchPseudofunctor) :=
    EtaleDiffLF.structurePresheaf_isSheaf_commRing X.X hX.isDeligneMumford
  haveI : IsIso (toSheafify (etaleTopology X.X.toSchPseudofunctor)
      (structurePresheaf X.X.toSchPseudofunctor)) :=
    isIso_toSheafify _ hF
  let φ : (((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
        (structurePresheaf X.X.toSchPseudofunctor)).obj.obj
          (op (⟨AlgSpace.ofScheme.obj W, t, ht⟩ :
            AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))) →+* Γ(W, ⊤) :=
    (representedGlobalSectionsEvaluation W).toRingHom.comp
      (((inv (toSheafify (etaleTopology X.X.toSchPseudofunctor)
        (structurePresheaf X.X.toSchPseudofunctor))).app
          (op (⟨AlgSpace.ofScheme.obj W, t, ht⟩ :
            AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))).hom)
  have h01 : (0 : (((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor)
        CommRingCat.{u + 1}).obj (structurePresheaf X.X.toSchPseudofunctor)).obj.obj
          (op (⟨AlgSpace.ofScheme.obj W, t, ht⟩ :
            AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor)))) ≠ 1 := by
    intro h
    have h2 := congrArg φ h
    simp only [map_zero, map_one] at h2
    exact zero_ne_one h2
  exact nontrivial_of_ne _ _ h01


/-- A nonzero section of `O'_X(Q)` restricts nonzero to some affine scheme chart over `Q`,
from the covering family of `affineEtale_coversByProperty` and separatedness. -/
private theorem exists_schemeChart_map_ne_zero {B : Scheme.{u}} (X : StackOver B)
    {Q : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor}
    {z : ((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
      (structurePresheaf X.X.toSchPseudofunctor)).obj.obj (op Q)} (hz : z ≠ 0) :
    ∃ (D : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack D) X.X)
      (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
      (g : (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
        AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor) ⟶ Q),
      (((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
      (structurePresheaf X.X.toSchPseudofunctor)).obj.map g.op).hom z ≠ 0 := by
  classical
  let Rc : Sheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1} :=
    (presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
      (structurePresheaf X.X.toSchPseudofunctor)
  obtain ⟨S, a, ha⟩ := Q.V.property.exists_etaleAtlas
  have hpre : ∀ i : S.affineCover.I₀,
      MorphismProperty.presheaf @Etale (yoneda.map (S.affineCover.f i) ≫ a) := fun i => by
    have hc : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      ⟨fun _ _ hf hg => by
        have := hf
        have := hg
        infer_instance⟩
    have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (P := @Etale.{u}) (F := yoneda)
    exact MorphismProperty.comp_mem _ _ _
      (MorphismProperty.relative_map (P := @Etale) (F := yoneda) inferInstance) ha.etale
  let φ : ∀ i : S.affineCover.I₀, AlgSpace.ofScheme.obj (S.affineCover.X i) ⟶ Q.V := fun i =>
    ObjectProperty.homMk (yoneda.map (S.affineCover.f i) ≫ a)
  have hφ : ∀ i, IsEtaleSpaceHom (φ i) := fun i =>
    (isEtaleSpaceHom_iff _).2 (isRepresentableEtale_of_presheaf _ (hpre i))
  let Y : S.affineCover.I₀ → AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor := fun i =>
    ⟨AlgSpace.ofScheme.obj (S.affineCover.X i),
      (CategoryTheory.Pseudofunctor.ofPresheafMap (φ i).hom ≫
        (Q.v : (ofAlgSpace Q.V).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) :
          (ofAlgSpace (AlgSpace.ofScheme.obj (S.affineCover.X i))).toSchPseudofunctor ⟶
            X.X.toSchPseudofunctor),
      compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 (hφ i)) Q.isEtale⟩
  let g : ∀ i, Y i ⟶ Q := fun i => (⟨φ i, Iso.refl _⟩ : EtaleSiteHom (Y i) Q)
  have hR : Presieve.ofArrows Y g ∈ (etalePrecoverage X.X.toSchPseudofunctor) Q := by
    refine ⟨?_, fun x => ?_⟩
    · rintro _ _ ⟨i⟩
      exact hφ i
    · obtain ⟨i, y, hy⟩ := exists_affineCover_point_lift ha x
      exact ⟨Y i, g i, ⟨i⟩, y, hy⟩
  have hRc : Presheaf.IsSheaf (etaleTopology X.X.toSchPseudofunctor) Rc.obj := Rc.property
  haveI : (etaleTopology X.X.toSchPseudofunctor).HasSheafCompose
      (forget CommRingCat.{u + 1}) :=
    Stacks.AlgebraicGeometry.hasSheafCompose_forget_commRingCat _
  have hf : Sieve.ofArrows Y g ∈ (etaleTopology X.X.toSchPseudofunctor) Q :=
    Precoverage.generate_mem_toGrothendieck hR
  obtain ⟨i, hi⟩ := exists_map_ne_zero_of_cover hRc g hf hz
  exact ⟨S.affineCover.X i, (Y i).v, (Y i).isEtale, g i, hi⟩

/-- A nonzero section on a reduced scheme chart becomes a unit after restriction to a nonempty
integral affine open chart inside it. -/
private theorem exists_integralChart_map_isUnit {B : Scheme.{u}} (X : StackOver B)
    (hX : IntegralSubstack.IntegralClosedSubstack X)
    (_hall : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.X.toSchPseudofunctor.obj T),
      hX.W.objects.prop T x)
    {D : Scheme.{u}} [AlgebraicGeometry.IsReduced D]
    (p : StackInGroupoids.Hom (schemeStack D) X.X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    {s : ((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
      (structurePresheaf X.X.toSchPseudofunctor)).obj.obj (op (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
      AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))} (hs : s ≠ 0) :
    ∃ (W : Scheme.{u}) (_ : IsAffine W) (_ : AlgebraicGeometry.IsIntegral W) (_ : Nonempty W)
      (t : StackInGroupoids.Hom (schemeStack W) X.X)
      (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
      (a : (⟨AlgSpace.ofScheme.obj W, t, ht⟩ :
        AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor) ⟶
        ⟨AlgSpace.ofScheme.obj D, p, hp⟩),
      IsUnit ((((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
      (structurePresheaf X.X.toSchPseudofunctor)).obj.map a.op).hom s) := by
  classical
  obtain ⟨U, hq, f, -, hUne, hunit⟩ :=
    exists_isUnit_restrict_of_ne_zero_reducedChart X.X hX.isDeligneMumford D p hp s hs
  obtain ⟨V, hVaff, hVne⟩ :
      ∃ V : U.toScheme.Opens, IsAffineOpen V ∧ (V : Set U.toScheme).Nonempty := by
    obtain ⟨⟨v, hv⟩⟩ := hUne
    obtain ⟨V, hVaff, hvV⟩ := Stacks.Chow.exists_isAffineOpen_mem (T := U.toScheme) ⟨v, hv⟩
    exact ⟨V, hVaff, ⟨⟨v, hv⟩, hvV⟩⟩
  haveI : IsAffine V.toScheme := hVaff
  haveI : AlgebraicGeometry.IsReduced V.toScheme := isReduced_of_isOpenImmersion (V.ι ≫ U.ι)
  obtain ⟨point, hpoint⟩ := hVne
  haveI : Nonempty V.toScheme := ⟨⟨point, hpoint⟩⟩
  have htV := openRestriction_isEtale X.X.toSchPseudofunctor U.toScheme
    ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map U.ι)).vcomp p) hq V
  obtain ⟨W, hWaff, hWne, hWint⟩ := exists_integral_affine_open_of_reduced_etale_chart
    hX _hall ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map V.ι)).vcomp
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map U.ι)).vcomp p)) htV
  haveI : IsAffine W.toScheme := hWaff
  obtain ⟨pointW, hpointW⟩ := hWne
  have htW := openRestriction_isEtale X.X.toSchPseudofunctor V.toScheme
    ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map V.ι)).vcomp
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map U.ι)).vcomp p)) htV W
  let Uobj : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj U.toScheme,
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map U.ι)).vcomp p, hq⟩
  let Vobj : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj V.toScheme,
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map V.ι)).vcomp
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map U.ι)).vcomp p), htV⟩
  let Wobj : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj W.toScheme,
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map W.ι)).vcomp
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map V.ι)).vcomp
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map U.ι)).vcomp p)), htW⟩
  let aV : Vobj ⟶ Uobj := ⟨AlgSpace.ofScheme.map V.ι, Iso.refl _⟩
  let aW : Wobj ⟶ Vobj := ⟨AlgSpace.ofScheme.map W.ι, Iso.refl _⟩
  refine ⟨W.toScheme, hWaff, hWint, ⟨⟨pointW, hpointW⟩⟩,
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map W.ι)).vcomp
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map V.ι)).vcomp
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map U.ι)).vcomp p)), htW, aW ≫ aV ≫ f, ?_⟩
  simp only [op_comp, Functor.map_comp, CommRingCat.hom_comp, RingHom.comp_apply]
  exact (hunit.map _).map _

/-- Let `X` be an integral stack over `B` (every object in its integral closed substack) and
`O'_X` the sheafification of its structure presheaf of commutative rings. If `x, y` in `O'_X(Q)`
agree after restriction along every arrow into `Q` from a nonempty integral affine scheme chart,
then `x = y`. -/
@[blueprint "def.stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.structure_sheaf_detection"]
theorem structureSheaf_eq_of_forall_integralChart_restrict {B : Scheme.{u}} (X : StackOver B)
    (hX : IntegralSubstack.IntegralClosedSubstack X)
    (_hall : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.X.toSchPseudofunctor.obj T),
      hX.W.objects.prop T x)
    {Q : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor}
    {x y : (((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
      (structurePresheaf X.X.toSchPseudofunctor)).obj.obj (op Q))}
    (h : ∀ (D : Scheme.{u}) [IsAffine D] [AlgebraicGeometry.IsIntegral D] [Nonempty D]
      (t : StackInGroupoids.Hom (schemeStack D) X.X)
      (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
      (r : (⟨AlgSpace.ofScheme.obj D, t, ht⟩ :
        AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor) ⟶ Q),
      (((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
        (structurePresheaf X.X.toSchPseudofunctor)).obj.map r.op).hom x =
      (((presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
        (structurePresheaf X.X.toSchPseudofunctor)).obj.map r.op).hom y) :
    x = y := by
  classical
  let Rc : Sheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1} :=
    (presheafToSheaf (etaleTopology X.X.toSchPseudofunctor) CommRingCat.{u + 1}).obj
      (structurePresheaf X.X.toSchPseudofunctor)
  by_contra hxy
  let z := x - y
  have hz : z ≠ 0 := sub_ne_zero.mpr hxy
  obtain ⟨D, p, hp, g, hg⟩ := exists_schemeChart_map_ne_zero X hz
  haveI : AlgebraicGeometry.IsReduced D := etaleChart_isReduced_of_integralClosedSubstack X hX _hall p hp
  obtain ⟨W, hWaff, hWint, hWne, t, ht, a, haunit⟩ :=
    exists_integralChart_map_isUnit X hX _hall p hp hg
  haveI : IsAffine W := hWaff
  haveI : AlgebraicGeometry.IsIntegral W := hWint
  haveI : Nonempty W := hWne
  haveI : Nontrivial (Rc.obj.obj (op (⟨AlgSpace.ofScheme.obj W, t, ht⟩ :
      AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))) :=
    nontrivial_structureSheaf_obj_public X hX t ht
  have hh := h W t ht (a ≫ g)
  have h0 : ((Rc.obj.map (a ≫ g).op).hom z) = 0 := by
    have e1 : ((Rc.obj.map (a ≫ g).op).hom) z =
        ((Rc.obj.map (a ≫ g).op).hom) x - ((Rc.obj.map (a ≫ g).op).hom) y := map_sub _ _ _
    rw [e1, hh, sub_self]
  have hrw : ((Rc.obj.map (a ≫ g).op).hom z) =
      ((Rc.obj.map a.op).hom ((Rc.obj.map g.op).hom z)) := by
    simp only [op_comp, Functor.map_comp, CommRingCat.hom_comp, RingHom.comp_apply]
  exact haunit.ne_zero (hrw.symm.trans h0)

end HodgeAtoms.Stack
