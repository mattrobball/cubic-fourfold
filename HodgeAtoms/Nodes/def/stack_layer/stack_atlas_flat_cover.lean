module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.finite_product_locally_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic

/-! # Smooth atlases of a stack covered by a scheme over an atlas of another stack -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

/-- The morphism of schemes under a section of the stack of a scheme. -/
local notation "pt" s:max => Pseudofunctor.ofPresheaf.objEquiv _ s

/-- Let `g : R ⟶ M` be a representable fppf cover, `p : R ⟶ Y` representable and flat, and
`Q'` a scheme forming a 2-Cartesian square over a smooth atlas `b` of `Y`. Then every smooth
atlas `a` of `M` has a flat surjective cover `V`, locally of finite presentation, mapping to `Q'`
compatibly, and `V` is flat over the atlas of `Y`. -/
@[blueprint "stack_atlas_flat_cover"]
theorem exists_flat_cover_of_smoothAtlas {M R Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom R M) (p : StackInGroupoids.Hom R Y)
    (hgf : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) g)
    (hgs : IsRepresentableWith (HoldsViaSome @Surjective) g)
    (hp : IsRepresentableWith (HoldsViaSome @Flat) p)
    (b : SmoothAtlas Y.toSchPseudofunctor) (a : SmoothAtlas M.toSchPseudofunctor)
    {Q' : Scheme.{u}} (ρ : StackInGroupoids.Hom (schemeStack Q') R) (w : Q' ⟶ b.U)
    (hsq : IsTwoCartesian ρ (schemeStackMap w) p b.map) :
    ∃ (V : Scheme.{u}) (v : V ⟶ a.U) (w' : V ⟶ Q'), Flat v ∧ LocallyOfFinitePresentation v ∧
      Surjective v ∧ Flat (w' ≫ w) ∧
      ∀ (T : Scheme.{u}) (h : T ⟶ V),
        Nonempty ((a.map.app ⟨op T⟩).toFunctor.obj ⟨⟨h ≫ v⟩⟩ ≅
          (g.app ⟨op T⟩).toFunctor.obj ((ρ.app ⟨op T⟩).toFunctor.obj ⟨⟨h ≫ w'⟩⟩)) := by
  have hρs : IsRepresentableWith (HoldsViaSome @Smooth) ρ :=
    isRepresentableWith_fst_of_isTwoCartesian hsq b.isSmooth
  have hρj : IsRepresentableWith (HoldsViaSome @Surjective) ρ :=
    isRepresentableWith_fst_of_isTwoCartesian hsq b.isSurjective
  have hwf : IsRepresentableWith (HoldsViaSome @Flat) (schemeStackMap w) :=
    isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap hsq) hp
  have hw : Flat w := by
    have h₁ : HoldsViaSome @Flat (yoneda.map w) := by
      have h := holdsViaSome_homOfStrongTrans (X := AlgSpace.ofScheme.obj Q') (T := b.U)
        (P := @Flat) (show _ from schemeStackMap w) hwf
      have e : homOfStrongTrans (X := yoneda.obj Q') (Y := yoneda.obj b.U)
          (show _ from schemeStackMap w) = yoneda.map w := by
        refine NatTrans.ext (funext fun c => ?_)
        ext x
        exact homOfStrongTrans_app _ c x
      exact e ▸ h
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists _).1 h₁
    have ha : EtaleAtlas (yoneda.map (yoneda.preimage π.a)) := by
      rw [yoneda.map_preimage]
      exact π.isEtaleAtlas
    have : Etale (yoneda.preimage π.a) := ((etaleAtlas_yoneda_map_iff _).1 ha).1
    have : Surjective (yoneda.preimage π.a) := ((etaleAtlas_yoneda_map_iff _).1 ha).2
    have : Flat (yoneda.preimage π.a ≫ w) := by
      have e : yoneda.preimage (π.a ≫ yoneda.map w) = yoneda.preimage π.a ≫ w :=
        yoneda.map_injective (by simp)
      exact e ▸ hπ
    exact Flat.of_comp_surjective (yoneda.preimage π.a) w
  have : (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}).IsStableUnderBaseChange :=
    MorphismProperty.IsStableUnderBaseChange.inf
  have hsf : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation))
      (ρ.vcomp g) := by
    refine compositionRepresentable_of_comp (fun k l hk hl => ?_) _ _ hρs hgf
    have : Smooth k := hk
    have : Flat l := hl.1
    have : LocallyOfFinitePresentation l := hl.2
    exact ⟨show Flat (k ≫ l) by infer_instance,
      show LocallyOfFinitePresentation (k ≫ l) by infer_instance⟩
  have hss : IsRepresentableWith (HoldsViaSome @Surjective) (ρ.vcomp g) := by
    refine compositionRepresentable_of_comp (fun k l hk hl => ?_) _ _ hρj hgs
    have : Surjective k := hk
    have : Surjective l := hl
    exact show Surjective (k ≫ l) by infer_instance
  obtain ⟨R₁, h₁⟩ := hsf.2.2 a.U a.map
  obtain ⟨R₂, h₂⟩ := hss.2.2 a.U a.map
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists _).1 h₁
  have hsurj : Surjective (yoneda.preimage (π.a ≫ R₁.toBase)) :=
    (holdsViaSome_iff_holdsViaEvery (P := @Surjective) (by simp) R₁.isAlgebraicSpace _).1
      (holdsViaSome_toBase_of_spaceRep_iso (R' := R₁) h₂) π
  have hsm : Smooth (yoneda.preimage (π.a ≫ R₁.toSource)) :=
    (holdsViaSome_iff_holdsViaEvery (P := @Smooth) (Or.inl rfl) R₁.isAlgebraicSpace _).1
      (holdsViaSome_smooth_toSource R₁ (schemeStack Q').isGroupoid a.isSmooth) π
  let v := yoneda.preimage (π.a ≫ R₁.toBase)
  let w' := yoneda.preimage (π.a ≫ R₁.toSource)
  have hv : yoneda.map v = π.a ≫ R₁.toBase := yoneda.map_preimage _
  have hw' : yoneda.map w' = π.a ≫ R₁.toSource := yoneda.map_preimage _
  have : Smooth w' := hsm
  refine ⟨π.U, v, w', hπ.1, hπ.2, hsurj, ?_, fun T h => ?_⟩
  · have := hw
    exact show Flat (w' ≫ w) by infer_instance
  · let x := π.a.app (op T) h
    let d := (R₁.equiv (op T)).obj
      (show ULift.{u + 1} (Discrete (R₁.space.obj (op T))) from ⟨⟨x⟩⟩)
    have hb : d.snd = ⟨⟨h ≫ v⟩⟩ := by
      refine (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj a.U) (op T)).injective ?_
      exact (congrArg (fun n : yoneda.obj π.U ⟶ yoneda.obj a.U => n.app (op T) h) hv).symm
    have hs : d.fst = ⟨⟨h ≫ w'⟩⟩ := by
      refine (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Q') (op T)).injective ?_
      exact (congrArg (fun n : yoneda.obj π.U ⟶ yoneda.obj Q' => n.app (op T) h) hw').symm
    exact ⟨(eqToIso (congrArg (a.map.app ⟨op T⟩).toFunctor.obj hb)).symm ≪≫ d.iso.symm ≪≫
      eqToIso (congrArg ((ρ.vcomp g).app ⟨op T⟩).toFunctor.obj hs)⟩

end HodgeAtoms.Stack
