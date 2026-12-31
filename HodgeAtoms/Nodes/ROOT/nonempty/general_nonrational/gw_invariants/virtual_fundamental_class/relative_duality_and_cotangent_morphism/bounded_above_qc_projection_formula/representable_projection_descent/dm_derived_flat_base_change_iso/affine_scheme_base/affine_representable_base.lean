module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_pullback_projection_space_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_preserves_sums_space_rep_chart_pair.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_iso_of_iso_underlying
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_chart_scheme_stack_transport
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.mono_comp_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry

/-!
# Morphisms of stacks represented by affine schemes
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- The property of a representing space: it is an affine scheme over the test scheme. -/
abbrev affineOverTest : BaseHomProperty.{u} := fun {F _} v =>
  ∃ (V : Scheme.{u}) (i : yoneda.obj V ≅ F), IsAffineHom (yoneda.preimage (i.hom ≫ v))

/-- Representability by affine schemes is stable under the second projection of a
2-fibre product. -/
theorem affineRepresentable_snd {F G H : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom F G) (g : StackInGroupoids.Hom H G)
    (hf : IsRepresentableWith affineOverTest.{u} f) :
    IsRepresentableWith affineOverTest.{u}
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g :
        StackInGroupoids.Hom (twoFibreProductStack f g) H) := by
  refine ⟨(twoFibreProductStack f g).isGroupoid, H.isGroupoid, fun V v => ?_⟩
  obtain ⟨R, hR⟩ := hf.2.2 V (v.vcomp g)
  obtain ⟨R', hR'⟩ := dmPullbackProjectionSpaceRep f g v R
  have hProperty := congrArg
    (fun a : Σ F : SchemePresheaf.{u}, F ⟶ yoneda.obj V => affineOverTest.{u} a.2) hR'
  exact ⟨R', hProperty.mpr hR⟩
/-- A morphism represented by affine schemes is quasi-compact and separated. -/
theorem affineRepresentable_qcSeparated {F G : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom F G) (hf : IsRepresentableWith affineOverTest.{u} f) :
    IsRepresentableWith (fun _ _ r => IsQuasiCompactHom r ∧ IsSeparatedHom r) f := by
  refine ⟨hf.1, hf.2.1, fun V v => ?_⟩
  obtain ⟨R, U, i, hi⟩ := hf.2.2 V v
  refine ⟨R, ?_⟩
  have hmap : yoneda.map (yoneda.preimage (i.hom ≫ R.toBase)) = i.hom ≫ R.toBase :=
    yoneda.map_preimage _
  have hbase : R.toBase = i.inv ≫ yoneda.map (yoneda.preimage (i.hom ≫ R.toBase)) := by
    rw [hmap, Iso.inv_hom_id_assoc]
  refine ⟨?_, ?_⟩
  · have hq : IsQuasiCompactHom
        (yoneda.map (yoneda.preimage (i.hom ≫ R.toBase))) :=
      (scheme_agreement _).2.2.2.2.2.2.1.mpr inferInstance
    intro W hW s
    haveI := hq W hW s
    have hpb : Limits.pullback R.toBase (yoneda.map s) ≅
        Limits.pullback (yoneda.map (yoneda.preimage (i.hom ≫ R.toBase))) (yoneda.map s) :=
      asIso (Limits.pullback.map _ _ _ _ i.inv (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id]; exact hbase) (by simp))
    exact (pointsMap_isHomeomorph hpb.inv).homeomorph.compactSpace
  · have hs : IsSeparatedHom
        (yoneda.map (yoneda.preimage (i.hom ≫ R.toBase))) :=
      (scheme_agreement _).2.2.2.2.2.1.mpr inferInstance
    have := isSeparatedHom_comp_of_mono i.inv _ hs
    rwa [← hbase] at this
/-- A morphism represented by affine schemes is represented by schemes. -/
theorem affineRepresentable_scheme {F G : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom F G) (hf : IsRepresentableWith affineOverTest.{u} f) :
    IsRepresentableWith (fun Z _ _ => Functor.IsRepresentable Z) f := by
  refine ⟨hf.1, hf.2.1, fun V v => ?_⟩
  obtain ⟨R, U, i, -⟩ := hf.2.2 V v
  exact ⟨R, Functor.IsRepresentable.mk' i⟩

/-- Every affine étale chart of the target of a morphism represented by affine schemes has a
cartesian section pair from an affine étale chart of the source. -/
theorem exists_affine_cartesian_chart {P Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom P Y) (hY : IsDeligneMumford Y) (hP : IsDeligneMumford P)
    (hf : IsRepresentableWith affineOverTest.{u} f)
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (hV : IsAffineEtaleObject V) :
    ∃ (W : AlgebraicSpaceEtaleObject P.toSchPseudofunctor)
      (s : (sectionPairPresheaf f V hY hP).obj (op W)), IsAffineEtaleObject W ∧
      ∀ T : AlgebraicSpaceEtaleObject P.toSchPseudofunctor,
        Function.Bijective (fun a : T ⟶ W => (sectionPairPresheaf f V hY hP).map a.op s) := by
  obtain ⟨A, hA, ⟨e⟩⟩ := id hV
  let a : StackInGroupoids.Hom (schemeStack A) Y :=
    Pseudofunctor.StrongTrans.vcomp (ofPresheafHom e.inv.hom) V.v
  have ha : IsRepresentableWith (HoldsViaSome @Etale) a := by
    have h := compositionRepresentableEtale _ _
      (isRepresentableWithEtale_ofPresheafMap_iso e.symm) V.isEtale
    exact h
  obtain ⟨R, U, i, hi⟩ := hf.2.2 A a
  obtain ⟨v, hv, c, -, hcart⟩ :=
    stackProperDirectImageSpaceRepChartPair_explicit hP hY f a ha R
  let k : (⟨AlgSpace.ofScheme.obj A, a, ha⟩ :
      AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) ⟶ V := ⟨e.inv, eqToIso rfl⟩
  have hkφ : IsIso k.φ := inferInstanceAs (IsIso e.inv)
  have hk : IsIso k := chart_iso_of_iso_underlying k hkφ
  let W : AlgebraicSpaceEtaleObject P.toSchPseudofunctor :=
    ⟨⟨R.space, R.isAlgebraicSpace⟩, v, hv⟩
  let s0 : (sectionPairPresheaf f ⟨AlgSpace.ofScheme.obj A, a, ha⟩ hY hP).obj (op W) :=
    ⟨ObjectProperty.homMk R.toBase, c⟩
  let τ := (sectionPairFunctor f hY hP).map k
  have hτ : IsIso τ := inferInstance
  refine ⟨W, τ.hom.app (op W) s0, ?_, fun T => ?_⟩
  · refine ⟨U, ?_, ⟨ObjectProperty.isoMk _ i.symm⟩⟩
    exact isAffine_of_isAffineHom (yoneda.preimage (i.hom ≫ R.toBase))
  · have heq : (fun b : T ⟶ W => (sectionPairPresheaf f V hY hP).map b.op (τ.hom.app (op W) s0)) =
        τ.hom.app (op T) ∘ fun b : T ⟶ W =>
          (sectionPairPresheaf f ⟨AlgSpace.ofScheme.obj A, a, ha⟩ hY hP).map b.op s0 := by
      funext b
      exact (τ.hom.naturality_apply b.op s0).symm
    rw [heq]
    have hbij : Function.Bijective (τ.hom.app (op T)) :=
      (CategoryTheory.isIso_iff_bijective _).mp inferInstance
    exact hbij.comp (hcart T)

end HodgeAtoms.Stack
