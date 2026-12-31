module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.chartCompatible
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.identity_point
public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_map_iso
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.chartCompatible.general.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.projection_separated
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.affine_line_density
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.rigidity_points
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.open_part_lift
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.deformation_space.flat_base_change
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.parameter_flat
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.canonical_special_fibre
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.flat_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.zero_fibre_flat
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.pointArrowLift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.lift_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.yoneda_restriction_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-!
# Rigidity lifts for deformation space and normal cone charts

Provides scheme-level rigidity for maps from a scheme flat over the affine line into a stack
deformation space, and uses it to construct compatible Grothendieck arrows on the deformation space
and normal cone charts under a flat base change.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Two maps from a scheme `T`, flat over the affine line, into a deformation space `D` with the
same parameter are 2-isomorphic via a 2-cell lifting a given 2-isomorphism of their projections to
the ambient stack `Z`. -/
theorem exists_iso_of_schemeStack_flat_parameter {k : Type u} [Field k]
    {W Z : StackOver (Spec (CommRingCat.of k))} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w) (hZ : IsSeparatedDMFiniteType Z)
    {T : Scheme.{u}} (f : T ⟶ 𝔸(PUnit.{u + 1}; Spec (CommRingCat.of k))) [Flat f]
    (l₁ l₂ : StackInGroupoids.Hom (schemeStack T) D.total.X)
    (hl₁ : l₁.vcomp D.parameter = schemeStackMap f)
    (hl₂ : l₂.vcomp D.parameter = schemeStackMap f)
    (ρ : @Iso ((schemeStack T).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show (schemeStack T).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from
        l₁.vcomp D.projection.left)
      (show (schemeStack T).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from
        l₂.vcomp D.projection.left)) :
    ∃ ψ : @Iso ((schemeStack T).toSchPseudofunctor ⟶ D.total.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory l₁ l₂,
      (Pseudofunctor.CoGrothendieck.map D.projection.left).map
        ((coGrothendieckMapIso ψ).hom.app ⟨T, homPoint (𝟙 T)⟩) =
      (coGrothendieckMapIso ρ).hom.app ⟨T, homPoint (𝟙 T)⟩ := by
  have := D.total.X.isGroupoid
  have hr : IsRepresentableWith IsSeparatedHom D.projection.left :=
    D.isRepresentableWith_isSeparatedHom_projection hZ
  let B := Spec (CommRingCat.of k)
  let O := (𝔸(PUnit.{u + 1}; B)).basicOpen (AffineSpace.coord B PUnit.unit)
  have : IsSchemeTheoreticallyDominant (f ⁻¹ᵁ O).ι :=
    isSchemeTheoreticallyDominant_preimage_basicOpen_coord f
  let W₀ := (f ⁻¹ᵁ O).toScheme
  let d : W₀ ⟶ T := (f ⁻¹ᵁ O).ι
  let x₀ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ := homPoint (𝟙 T)
  let xW : (schemeStack T).toSchPseudofunctor.obj ⟨op W₀⟩ :=
    ((schemeStack T).toSchPseudofunctor.map d.op.toLoc).toFunctor.obj x₀
  have hparam : ∀ (l : StackInGroupoids.Hom (schemeStack T) D.total.X),
      l.vcomp D.parameter = schemeStackMap f →
      ((D.parameter.app ⟨op W₀⟩).toFunctor.obj ((l.app ⟨op W₀⟩).toFunctor.obj xW)).down.as =
        (f ∣_ O) ≫ O.ι := by
    intro l hl
    have h1 := congrArg (fun m : StackInGroupoids.Hom (schemeStack T)
        (schemeStack 𝔸(PUnit.{u + 1}; B)) => ((m.app ⟨op W₀⟩).toFunctor.obj xW).down.as) hl
    refine h1.trans ?_
    change (d ≫ 𝟙 T) ≫ f = (f ∣_ O) ≫ O.ι
    rw [Category.comp_id, morphismRestrict_ι]
  obtain ⟨τ, hτ⟩ := D.exists_map_projection_eq hZ
    ((l₁.app ⟨op W₀⟩).toFunctor.obj xW) ((l₂.app ⟨op W₀⟩).toFunctor.obj xW)
    (f ∣_ O) (hparam l₁ hl₁) (hparam l₂ hl₂) ((ρ.hom.as.app ⟨op W₀⟩).toNatTrans.app xW)
  -- Transport τ along the naturality isomorphisms of l₁ and l₂ at d
  let n₁ := (l₁.naturality d.op.toLoc).hom.toNatTrans.app x₀
  let n₂ := (l₂.naturality d.op.toLoc).hom.toNatTrans.app x₀
  let τ' := inv n₁ ≫ τ ≫ n₂
  have hτ' : (D.projection.left.app ⟨op W₀⟩).toFunctor.map τ' ≫
        (D.projection.left.naturality d.op.toLoc).hom.toNatTrans.app
          ((l₂.app ⟨op T⟩).toFunctor.obj x₀) =
      (D.projection.left.naturality d.op.toLoc).hom.toNatTrans.app
          ((l₁.app ⟨op T⟩).toFunctor.obj x₀) ≫
        (Z.X.toSchPseudofunctor.map d.op.toLoc).toFunctor.map
          ((ρ.hom.as.app ⟨op T⟩).toNatTrans.app x₀) := by
    have hnat := modification_naturality_app ρ.hom.as d.op.toLoc x₀
    have hv₁ := vcomp_naturality_app_public.{u + 1, u, u + 1} l₁ D.projection.left d.op.toLoc x₀
    have hv₂ := vcomp_naturality_app_public.{u + 1, u, u + 1} l₂ D.projection.left d.op.toLoc x₀
    have h3 : (D.projection.left.app ⟨op W₀⟩).toFunctor.map τ ≫
          (D.projection.left.app ⟨op W₀⟩).toFunctor.map n₂ ≫
          (D.projection.left.naturality d.op.toLoc).hom.toNatTrans.app
            ((l₂.app ⟨op T⟩).toFunctor.obj x₀) =
        ((D.projection.left.app ⟨op W₀⟩).toFunctor.map n₁ ≫
          (D.projection.left.naturality d.op.toLoc).hom.toNatTrans.app
            ((l₁.app ⟨op T⟩).toFunctor.obj x₀)) ≫
          (Z.X.toSchPseudofunctor.map d.op.toLoc).toFunctor.map
            ((ρ.hom.as.app ⟨op T⟩).toNatTrans.app x₀) :=
      (congrArg₂ (· ≫ ·) hτ hv₂.symm).trans (hnat.trans (congrArg (· ≫ _) hv₁))
    dsimp only [τ']
    rw [Functor.map_comp, Functor.map_comp, Functor.map_inv, Category.assoc, Category.assoc,
      IsIso.inv_comp_eq]
    exact h3.trans (Category.assoc _ _ _)
  obtain ⟨θ, hθ⟩ := exists_map_eq_of_isSchemeTheoreticallyDominant D.projection.left hr d
    ((l₁.app ⟨op T⟩).toFunctor.obj x₀) ((l₂.app ⟨op T⟩).toFunctor.obj x₀)
    ((ρ.hom.as.app ⟨op T⟩).toNatTrans.app x₀) τ' hτ'
  obtain ⟨η, hη⟩ := exists_modification_app_identityPoint (p := l₁) (q := l₂) θ
  obtain ⟨ψ, hψ⟩ := exists_iso_of_two_cell (Y := D.total.X) η
  refine ⟨ψ, ?_⟩
  rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app]
  dsimp only
  erw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι]
  rw [hψ, hη, hθ]
  rfl

/-- Every morphism from the normal cone to the deformation space satisfying
`IsCanonicalDeformationSpecialFibre` is the pullback of the zero section of the affine line. -/
theorem isCanonicalDeformationSpecialFibre_isPullback {U T : Scheme.{u}} (i : U ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i]
    (s : (Over.mk i.normalConeToBase).left ⟶
      (Scheme.IdealSheafData.deformationSpace i.ker).left)
    (hs : IsCanonicalDeformationSpecialFibre i s) :
    IsPullback s (i.normalConeToBase ≫ i) (Scheme.IdealSheafData.deformationSpace i.ker).hom
      (AffineSpace.homOfVector (𝟙 T) fun _ => 0) := by
  obtain ⟨s₀, hs₀, hsp₀⟩ := exists_isCanonicalDeformationSpecialFibre i
  have sqId : IsPullback i (𝟙 U) (𝟙 T) i := (IsPullback.id_horiz i).flip
  obtain ⟨p, hp_pb, hp_lin⟩ := exists_normalCone_flat_comparison sqId
  have hmid : 𝟙 (Scheme.IdealSheafData.deformationSpace i.ker).left ≫
      (Scheme.IdealSheafData.deformationSpace i.ker).hom =
      (Scheme.IdealSheafData.deformationSpace i.ker).hom ≫ AffineSpace.map PUnit.{u + 1} (𝟙 T) := by
    rw [Category.id_comp]
    refine AffineSpace.hom_ext ?_ fun k => ?_
    · rw [Category.assoc, AffineSpace.map_over, Category.comp_id]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord]
  have hps : p.left ≫ s₀ = s := by
    have h := canonicalSpecialFibre_flat_comparison sqId p hp_lin (𝟙 _) hmid s₀ hs₀ hsp₀ s hs
    exact h.trans (Category.comp_id s)
  have : IsIso p.left :=
    (MorphismProperty.isomorphisms Scheme.{u}).of_isPullback hp_pb.flip
      (show IsIso (𝟙 U) from inferInstance)
  have hp_base : p.left ≫ i.normalConeToBase = i.normalConeToBase :=
    (Over.w p).trans (Category.comp_id _)
  refine IsPullback.of_iso hsp₀ (asIso p.left).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ (by simp) (by simp)
  · simp [hps]
  · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, asIso_inv, ← Category.assoc,
      (IsIso.inv_comp_eq p.left).2 hp_base.symm]

/-- Under a flat base change of closed base-change charts over a parameter-preserving map of
deformation spaces, there is a scheme morphism of deformation spaces and a Grothendieck arrow
between the corresponding chart points commuting with the projections to `Z`. -/
theorem exists_arrow_deformation_baseChange {k : Type u} [Field k]
    {W Z W₁ Z₁ : StackOver (Spec (CommRingCat.of k))}
    {w : StackOver.Hom W Z} {w₁ : StackOver.Hom W₁ Z₁}
    (D : StackDeformationSpace w) (D₁ : StackDeformationSpace w₁)
    (hZ : IsSeparatedDMFiniteType Z)
    (p : StackOver.Hom Z₁ Z)
    (m : StackOver.Hom D₁.total D.total)
    (hmpar : m.left.vcomp D.parameter = D₁.parameter)
    (μ : @Iso (D₁.total.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D₁.total.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from
        m.left.vcomp D.projection.left)
      (show D₁.total.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from
        D₁.projection.left.vcomp p.left))
    (B₁ : ClosedBaseChangeChart w₁.left) (B : ClosedBaseChangeChart w.left)
    {gW_base : B₁.u.base ⟶ B.u.base}
    (gZ : (Pseudofunctor.CoGrothendieck.map p.left).obj (schemePointObject B₁.t) ⟶
      schemePointObject B.t)
    [Flat (show B₁.T ⟶ B.T from gZ.base)]
    (sqB : IsPullback B₁.immersion gW_base (show B₁.T ⟶ B.T from gZ.base) B.immersion)
    (dB₁ : StackInGroupoids.Hom
      (schemeStack (Scheme.IdealSheafData.deformationSpace B₁.immersion.ker).left) D₁.total.X)
    (hdB₁_par : dB₁.vcomp D₁.parameter =
      schemeStackMap ((Scheme.IdealSheafData.deformationSpace B₁.immersion.ker).hom ≫
        AffineSpace.map PUnit.{u + 1}
          (show B₁.T ⟶ Spec (CommRingCat.of k) from
            Z₁.str ((B₁.t.app ⟨op B₁.T⟩).toFunctor.obj ⟨⟨𝟙 B₁.T⟩⟩))))
    (dB : StackInGroupoids.Hom
      (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left) D.total.X)
    (hdB_par : dB.vcomp D.parameter =
      schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
        AffineSpace.map PUnit.{u + 1}
          (show B.T ⟶ Spec (CommRingCat.of k) from
            Z.str ((B.t.app ⟨op B.T⟩).toFunctor.obj ⟨⟨𝟙 B.T⟩⟩))))
    (σ₁ : @Iso ((schemeStack (Scheme.IdealSheafData.deformationSpace B₁.immersion.ker).left).toSchPseudofunctor ⟶
        Z₁.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (show _ ⟶ _ from dB₁.vcomp D₁.projection.left)
      (show _ ⟶ _ from
        (schemeStackMap ((Scheme.IdealSheafData.deformationSpace B₁.immersion.ker).hom ≫
          (𝔸(PUnit.{u + 1}; B₁.T) ↘ B₁.T))).vcomp B₁.t))
    (σ : @Iso ((schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶
        Z.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (show _ ⟶ _ from dB.vcomp D.projection.left)
      (show _ ⟶ _ from
        (schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
          (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))).vcomp B.t))
    (cTerm₁ : (Pseudofunctor.CoGrothendieck.map D₁.projection.left).obj (schemePointObject dB₁) ⟶
      schemePointObject B₁.t)
    (hcTerm₁ : cTerm₁ = (coGrothendieckMapIso σ₁).hom.app
        ⟨(Scheme.IdealSheafData.deformationSpace B₁.immersion.ker).left, homPoint (𝟙 _)⟩ ≫
      evalArrow B₁.t ((Scheme.IdealSheafData.deformationSpace B₁.immersion.ker).hom ≫
        (𝔸(PUnit.{u + 1}; B₁.T) ↘ B₁.T)))
    (cTerm : (Pseudofunctor.CoGrothendieck.map D.projection.left).obj (schemePointObject dB) ⟶
      schemePointObject B.t)
    (hcTerm : cTerm = (coGrothendieckMapIso σ).hom.app
        ⟨(Scheme.IdealSheafData.deformationSpace B.immersion.ker).left, homPoint (𝟙 _)⟩ ≫
      evalArrow B.t ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
        (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))) :
    ∃ (φ_D : (Scheme.IdealSheafData.deformationSpace B₁.immersion.ker).left ⟶
        (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left)
      (m_D : (Pseudofunctor.CoGrothendieck.map m.left).obj (schemePointObject dB₁) ⟶
        schemePointObject dB),
      φ_D ≫ (Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom =
        (Scheme.IdealSheafData.deformationSpace B₁.immersion.ker).hom ≫
          AffineSpace.map PUnit.{u + 1} (show B₁.T ⟶ B.T from gZ.base) ∧
      m_D.base = φ_D ∧
      (Pseudofunctor.CoGrothendieck.map D.projection.left).map m_D ≫ cTerm =
        (coGrothendieckMapIso μ).hom.app (schemePointObject dB₁) ≫
          (Pseudofunctor.CoGrothendieck.map p.left).map cTerm₁ ≫ gZ := by
  let Dd₁ := Scheme.IdealSheafData.deformationSpace B₁.immersion.ker
  let Dd := Scheme.IdealSheafData.deformationSpace B.immersion.ker
  let g0₁ : Dd₁.left ⟶ B₁.T := Dd₁.hom ≫ (𝔸(PUnit.{u + 1}; B₁.T) ↘ B₁.T)
  let g0 : Dd.left ⟶ B.T := Dd.hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)
  let r : B₁.T ⟶ B.T := gZ.base
  -- Construct φ_D from flat base change of deformation spaces
  have hφ_ex : ∃ φ_D : Dd₁.left ⟶ Dd.left,
      IsPullback φ_D Dd₁.hom Dd.hom (AffineSpace.map PUnit.{u + 1} r) := by
    have h := Scheme.IdealSheafData.exists_deformationSpace_comap_isPullback r B.immersion.ker
    rwa [← Scheme.IdealSheafData.ker_eq_comap_of_isPullback B.immersion sqB] at h
  obtain ⟨φ_D, hφ_pb⟩ := hφ_ex
  have hφ_hom : φ_D ≫ Dd.hom = Dd₁.hom ≫ AffineSpace.map PUnit.{u + 1} r := hφ_pb.w
  have hφ_g0 : φ_D ≫ g0 = g0₁ ≫ r := by
    dsimp only [g0, g0₁]
    rw [← Category.assoc, hφ_hom, Category.assoc, AffineSpace.map_over, Category.assoc]
  -- Compare structure maps of B₁.T and B.T over Spec k
  have hstr : r ≫ Z.str ((B.t.app ⟨op B.T⟩).toFunctor.obj ⟨⟨𝟙 B.T⟩⟩) =
      Z₁.str ((B₁.t.app ⟨op B₁.T⟩).toFunctor.obj ⟨⟨𝟙 B₁.T⟩⟩) := by
    have hp_str : Z.str ((p.left.app ⟨op B₁.T⟩).toFunctor.obj
        ((B₁.t.app ⟨op B₁.T⟩).toFunctor.obj ⟨⟨𝟙 B₁.T⟩⟩)) =
        Z₁.str ((B₁.t.app ⟨op B₁.T⟩).toFunctor.obj ⟨⟨𝟙 B₁.T⟩⟩) :=
      StackOver.Hom.str_app p B₁.T _
    rw [← hp_str]
    have h1 := ((Z.toBase.app ⟨op B₁.T⟩).toFunctor.map gZ.fiber)
    have h2 := (Z.toBase.naturality r.op.toLoc).hom.toNatTrans.app
      ((B.t.app ⟨op B.T⟩).toFunctor.obj ⟨⟨𝟙 B.T⟩⟩)
    have h12 := Discrete.eq_of_hom (h1 ≫ h2)
    exact h12.symm
  -- Both l₁ and l₂ have the same flat parameter f_par
  let f_par : Dd₁.left ⟶ 𝔸(PUnit.{u + 1}; Spec (CommRingCat.of k)) :=
    Dd₁.hom ≫ AffineSpace.map PUnit.{u + 1}
      (Z₁.str ((B₁.t.app ⟨op B₁.T⟩).toFunctor.obj ⟨⟨𝟙 B₁.T⟩⟩))
  have : Flat f_par := flat_deformationSpace_affineSpaceMap
    (Z₁.str ((B₁.t.app ⟨op B₁.T⟩).toFunctor.obj ⟨⟨𝟙 B₁.T⟩⟩)) B₁.immersion.ker
  let l₁ : StackInGroupoids.Hom (schemeStack Dd₁.left) D.total.X := dB₁.vcomp m.left
  let l₂ : StackInGroupoids.Hom (schemeStack Dd₁.left) D.total.X := (schemeStackMap φ_D).vcomp dB
  have hl₁ : l₁.vcomp D.parameter = schemeStackMap f_par := by
    change (dB₁.vcomp m.left).vcomp D.parameter = schemeStackMap f_par
    rw [strongTrans_vcomp_assoc, hmpar, hdB₁_par]
  have hl₂ : l₂.vcomp D.parameter = schemeStackMap f_par := by
    change ((schemeStackMap φ_D).vcomp dB).vcomp D.parameter = schemeStackMap f_par
    rw [strongTrans_vcomp_assoc, hdB_par, ← schemeStackMap_comp_eq]
    congr 1
    rw [← Category.assoc, hφ_hom, Category.assoc]
    congr 1
    refine AffineSpace.hom_ext ?_ fun j => ?_
    · rw [Category.assoc, AffineSpace.map_over, AffineSpace.map_over,
        AffineSpace.map_over_assoc, hstr]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        AffineSpace.map_appTop_coord, AffineSpace.map_appTop_coord, AffineSpace.map_appTop_coord]
  -- Lift gZ to a 2-isomorphism eZ : B₁.t.vcomp p.left ≅ (schemeStackMap r).vcomp B.t
  obtain ⟨eZ, heZ⟩ := exists_iso_pointArrow_eval
    (D := Z.X) (P := B₁.T) (U := B.T) (j := B₁.t.vcomp p.left) (j' := B.t) gZ r rfl
  -- Build ρ : l₁.vcomp D.projection.left ≅ l₂.vcomp D.projection.left
  let k_sch : Dd₁.left ⟶ B.T := g0₁ ≫ r
  let i1 : @Iso ((schemeStack Dd₁.left).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (l₁.vcomp D.projection.left)
      (dB₁.vcomp (m.left.vcomp D.projection.left)) :=
    eqToIso (strongTrans_vcomp_assoc dB₁ m.left D.projection.left)
  let i2 : @Iso ((schemeStack Dd₁.left).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (dB₁.vcomp (m.left.vcomp D.projection.left))
      (dB₁.vcomp (D₁.projection.left.vcomp p.left)) :=
    @Bicategory.whiskerLeftIso SchPseudofunctor _ (schemeStack Dd₁.left).toSchPseudofunctor
      D₁.total.X.toSchPseudofunctor Z.X.toSchPseudofunctor dB₁ _ _ μ
  let i3 : @Iso ((schemeStack Dd₁.left).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (dB₁.vcomp (D₁.projection.left.vcomp p.left))
      ((dB₁.vcomp D₁.projection.left).vcomp p.left) :=
    eqToIso (strongTrans_vcomp_assoc dB₁ D₁.projection.left p.left).symm
  let i4 : @Iso ((schemeStack Dd₁.left).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((dB₁.vcomp D₁.projection.left).vcomp p.left)
      (((schemeStackMap g0₁).vcomp B₁.t).vcomp p.left) :=
    @Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack Dd₁.left).toSchPseudofunctor
      Z₁.X.toSchPseudofunctor Z.X.toSchPseudofunctor _ _ σ₁ p.left
  let i5 : @Iso ((schemeStack Dd₁.left).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (((schemeStackMap g0₁).vcomp B₁.t).vcomp p.left)
      ((schemeStackMap g0₁).vcomp (B₁.t.vcomp p.left)) :=
    eqToIso (strongTrans_vcomp_assoc (schemeStackMap g0₁) B₁.t p.left)
  let i6 : @Iso ((schemeStack Dd₁.left).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((schemeStackMap g0₁).vcomp (B₁.t.vcomp p.left))
      ((schemeStackMap g0₁).vcomp ((schemeStackMap r).vcomp B.t)) :=
    @Bicategory.whiskerLeftIso SchPseudofunctor _ (schemeStack Dd₁.left).toSchPseudofunctor
      (schemeStack B₁.T).toSchPseudofunctor Z.X.toSchPseudofunctor (schemeStackMap g0₁) _ _ eZ
  let i7 : @Iso ((schemeStack Dd₁.left).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap g0₁).vcomp ((schemeStackMap r).vcomp B.t))
      (((schemeStackMap g0₁).vcomp (schemeStackMap r)).vcomp B.t) :=
    eqToIso (strongTrans_vcomp_assoc (schemeStackMap g0₁) (schemeStackMap r) B.t).symm
  let i8 : @Iso ((schemeStack Dd₁.left).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (((schemeStackMap g0₁).vcomp (schemeStackMap r)).vcomp B.t)
      ((schemeStackMap k_sch).vcomp B.t) :=
    @Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack Dd₁.left).toSchPseudofunctor
      (schemeStack B.T).toSchPseudofunctor Z.X.toSchPseudofunctor _ _
      (schemeStackMapCompIso g0₁ r k_sch rfl) B.t
  let i9 : @Iso ((schemeStack Dd₁.left).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((schemeStackMap k_sch).vcomp B.t)
      (((schemeStackMap φ_D).vcomp (schemeStackMap g0)).vcomp B.t) :=
    @Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack Dd₁.left).toSchPseudofunctor
      (schemeStack B.T).toSchPseudofunctor Z.X.toSchPseudofunctor _ _
      (schemeStackMapCompIso φ_D g0 k_sch hφ_g0).symm B.t
  let i10 : @Iso ((schemeStack Dd₁.left).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (((schemeStackMap φ_D).vcomp (schemeStackMap g0)).vcomp B.t)
      ((schemeStackMap φ_D).vcomp ((schemeStackMap g0).vcomp B.t)) :=
    eqToIso (strongTrans_vcomp_assoc (schemeStackMap φ_D) (schemeStackMap g0) B.t)
  let i11 : @Iso ((schemeStack Dd₁.left).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap φ_D).vcomp ((schemeStackMap g0).vcomp B.t))
      ((schemeStackMap φ_D).vcomp (dB.vcomp D.projection.left)) :=
    @Bicategory.whiskerLeftIso SchPseudofunctor _ (schemeStack Dd₁.left).toSchPseudofunctor
      (schemeStack Dd.left).toSchPseudofunctor Z.X.toSchPseudofunctor (schemeStackMap φ_D) _ _
      σ.symm
  let i12 : @Iso ((schemeStack Dd₁.left).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap φ_D).vcomp (dB.vcomp D.projection.left))
      (l₂.vcomp D.projection.left) :=
    eqToIso (strongTrans_vcomp_assoc (schemeStackMap φ_D) dB D.projection.left).symm
  let ρ := i1 ≪≫ i2 ≪≫ i3 ≪≫ i4 ≪≫ i5 ≪≫ i6 ≪≫ i7 ≪≫ i8 ≪≫ i9 ≪≫ i10 ≪≫ i11 ≪≫ i12
  obtain ⟨ψ, hψ⟩ := exists_iso_of_schemeStack_flat_parameter D hZ f_par l₁ l₂ hl₁ hl₂ ρ
  let pt : ∀ (P : Scheme.{u}), (schemeStack P).toSchPseudofunctor.CoGrothendieck :=
    fun P => ⟨P, homPoint (𝟙 P)⟩
  let m_D : (Pseudofunctor.CoGrothendieck.map m.left).obj (schemePointObject dB₁) ⟶
      schemePointObject dB :=
    (coGrothendieckMapIso ψ).hom.app (pt Dd₁.left) ≫ evalArrow dB φ_D
  have hm_D_base : m_D.base = φ_D := by
    simp only [m_D, Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      coGrothendieckMapIso_hom_app, Pseudofunctor.CoGrothendieck.ι_map_base, evalArrow_base]
    exact Category.id_comp φ_D
  refine ⟨φ_D, m_D, hφ_hom, hm_D_base, ?_⟩
  have hMapIso_trans : ∀ {X : StackInGroupoids.{u}} {T : Scheme.{u}}
      {a b c : StackInGroupoids.Hom (schemeStack T) X}
      (e1 : @Iso ((schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory a b)
      (e2 : @Iso ((schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory b c)
      (x : (schemeStack T).toSchPseudofunctor.CoGrothendieck),
      (coGrothendieckMapIso (e1 ≪≫ e2)).hom.app x =
        (coGrothendieckMapIso e1).hom.app x ≫ (coGrothendieckMapIso e2).hom.app x := by
    intro X T a b c e1 e2 x
    rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app,
      Iso.trans_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      CategoryTheory.Cat.Hom.toNatTrans_comp]
    simp only [CategoryTheory.NatTrans.comp_app]
    rw [Functor.map_comp]
  have hMapIso_inv : ∀ {X : StackInGroupoids.{u}} {T : Scheme.{u}}
      {a b : StackInGroupoids.Hom (schemeStack T) X}
      (e : @Iso ((schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory a b)
      (x : (schemeStack T).toSchPseudofunctor.CoGrothendieck),
      (coGrothendieckMapIso e.symm).hom.app x = (coGrothendieckMapIso e).inv.app x := by
    intro X T a b e x
    have hc : (coGrothendieckMapIso e).hom.app x ≫ (coGrothendieckMapIso e.symm).hom.app x = 𝟙 _ := by
      rw [← hMapIso_trans e e.symm x]
      have he : e ≪≫ e.symm = @Iso.refl ((schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory a := by
        apply @CategoryTheory.Iso.ext ((schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory _ _ _ _
        simp
      rw [he, coGrothendieckMapIso_hom_app]
      simp only [Iso.refl_hom, Pseudofunctor.StrongTrans.homCategory_id_as_app,
        CategoryTheory.Cat.Hom₂.id_app]
      exact (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor x.base).map_id _
    simpa using CategoryTheory.IsIso.eq_inv_of_hom_inv_id hc
  have hMapIso_eqToIso : ∀ {F G : SchPseudofunctor.{u}}
      {a b : Pseudofunctor.StrongTrans F G} (he : a = b) (x : Pseudofunctor.CoGrothendieck F),
      (coGrothendieckMapIso
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory a b he)).hom.app x =
        eqToHom (congrArg (fun k => (Pseudofunctor.CoGrothendieck.map k).obj x) he) := by
    intro F G a b he x
    subst he
    change (coGrothendieckMapIso
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory a a rfl)).hom.app x =
      eqToHom (rfl : (Pseudofunctor.CoGrothendieck.map a).obj x =
        (Pseudofunctor.CoGrothendieck.map a).obj x)
    rw [eqToIso_refl, eqToHom_refl, coGrothendieckMapIso_hom_app]
    simp only [Iso.refl_hom, Pseudofunctor.StrongTrans.homCategory_id_as_app,
      CategoryTheory.Cat.Hom₂.id_app]
    exact (Pseudofunctor.CoGrothendieck.ι G x.base).map_id _
  have hAssoc_eval : ∀ {X Y Z' Q : StackInGroupoids.{u}}
      (f : StackInGroupoids.Hom X Y) (g : StackInGroupoids.Hom Y Z') (k : StackInGroupoids.Hom Z' Q)
      (x : X.toSchPseudofunctor.CoGrothendieck),
      (coGrothendieckMapIso
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory
          ((f.vcomp g).vcomp k) (f.vcomp (g.vcomp k))
          (strongTrans_vcomp_assoc f g k))).hom.app x =
        𝟙 ((Pseudofunctor.CoGrothendieck.map ((f.vcomp g).vcomp k)).obj x) := by
    intro X Y Z' Q f g k x; rw [hMapIso_eqToIso]; exact eqToHom_refl _ _
  have hAssoc_symm_eval : ∀ {X Y Z' Q : StackInGroupoids.{u}}
      (f : StackInGroupoids.Hom X Y) (g : StackInGroupoids.Hom Y Z') (k : StackInGroupoids.Hom Z' Q)
      (x : X.toSchPseudofunctor.CoGrothendieck),
      (coGrothendieckMapIso
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory
          (f.vcomp (g.vcomp k)) ((f.vcomp g).vcomp k)
          (strongTrans_vcomp_assoc f g k).symm)).hom.app x =
        𝟙 ((Pseudofunctor.CoGrothendieck.map (f.vcomp (g.vcomp k))).obj x) := by
    intro X Y Z' Q f g k x; rw [hMapIso_eqToIso]; exact eqToHom_refl _ _
  have hWhiskerR : ∀ {C : Scheme.{u}} {X Y : StackInGroupoids.{u}}
      (q : StackInGroupoids.Hom X Y) {f g : StackInGroupoids.Hom (schemeStack C) X}
      (e : @Iso ((schemeStack C).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory f g)
      (x : (schemeStack C).toSchPseudofunctor.CoGrothendieck),
      (Pseudofunctor.CoGrothendieck.map q).map ((coGrothendieckMapIso e).hom.app x) =
        (coGrothendieckMapIso
          (@Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack C).toSchPseudofunctor
            X.toSchPseudofunctor Y.toSchPseudofunctor f g e q)).hom.app x := by
    intro C X Y q f g e x
    rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app,
      Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι,
      Bicategory.whiskerRightIso_hom, Pseudofunctor.StrongTrans.whiskerRight_as_app,
      CategoryTheory.Cat.whiskerRight_app]
  have hWhiskerL : ∀ {C : Scheme.{u}} {D' Q : StackInGroupoids.{u}}
      {a b : StackInGroupoids.Hom D' Q} (f : StackInGroupoids.Hom (schemeStack C) D')
      (e : @Iso (D'.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory a b)
      (x : (schemeStack C).toSchPseudofunctor.CoGrothendieck),
      (coGrothendieckMapIso
        (@Bicategory.whiskerLeftIso SchPseudofunctor _ (schemeStack C).toSchPseudofunctor
          D'.toSchPseudofunctor Q.toSchPseudofunctor f a b e)).hom.app x =
        (coGrothendieckMapIso e).hom.app ((Pseudofunctor.CoGrothendieck.map f).obj x) := by
    intro C D' Q a b f e x
    rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app,
      Bicategory.whiskerLeftIso_hom, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      CategoryTheory.Cat.whiskerLeft_app]
    rfl
  have hMap_evalArrow := @map_evalArrow
  have hEval_nat := @evalArrow_naturality
  have hCompIso_eval := @compIso_evalArrow
  -- Evaluate LHS
  dsimp only [m_D]
  rw [Functor.map_comp, Category.assoc, hψ, hcTerm, hcTerm₁,
    hMap_evalArrow D.projection.left dB φ_D, ← Category.assoc (evalArrow (dB.vcomp D.projection.left) φ_D),
    hEval_nat σ φ_D, Category.assoc]
  -- Expand ρ at pt Dd₁.left
  dsimp only [ρ]
  simp only [hMapIso_trans, Category.assoc]
  rw [hAssoc_eval dB₁ m.left D.projection.left (pt Dd₁.left),
    hAssoc_symm_eval dB₁ D₁.projection.left p.left (pt Dd₁.left),
    hAssoc_eval (schemeStackMap g0₁) B₁.t p.left (pt Dd₁.left),
    hAssoc_symm_eval (schemeStackMap g0₁) (schemeStackMap r) B.t (pt Dd₁.left),
    hAssoc_eval (schemeStackMap φ_D) (schemeStackMap g0) B.t (pt Dd₁.left),
    hAssoc_symm_eval (schemeStackMap φ_D) dB D.projection.left (pt Dd₁.left),
    hWhiskerL dB₁ μ (pt Dd₁.left),
    ← hWhiskerR p.left σ₁ (pt Dd₁.left),
    hWhiskerL (schemeStackMap g0₁) eZ (pt Dd₁.left),
    ← hWhiskerR B.t (schemeStackMapCompIso g0₁ r k_sch rfl) (pt Dd₁.left),
    ← hWhiskerR B.t (schemeStackMapCompIso φ_D g0 k_sch hφ_g0).symm (pt Dd₁.left),
    hWhiskerL (schemeStackMap φ_D) σ.symm (pt Dd₁.left)]
  repeat erw [Category.id_comp]
  -- Cancel σ.symm with σ
  have hσ_cancel : (coGrothendieckMapIso σ.symm).hom.app
        ((Pseudofunctor.CoGrothendieck.map (schemeStackMap φ_D)).obj (pt Dd₁.left)) ≫
      (coGrothendieckMapIso σ).hom.app (⟨Dd₁.left, homPoint φ_D⟩ :
        (schemeStack Dd.left).toSchPseudofunctor.CoGrothendieck) = 𝟙 _ := by
    rw [hMapIso_inv σ]
    exact (coGrothendieckMapIso σ).inv_hom_id_app _
  rw [← Category.assoc ((coGrothendieckMapIso σ.symm).hom.app _), hσ_cancel, Category.id_comp]
  -- Replace evalArrow ((schemeStackMap g0).vcomp B.t) φ_D ≫ evalArrow B.t g0 using hCompIso_eval
  rw [← hCompIso_eval B.t φ_D g0 k_sch hφ_g0]
  rw [← Category.assoc ((Pseudofunctor.CoGrothendieck.map B.t).map
        ((coGrothendieckMapIso (schemeStackMapCompIso φ_D g0 k_sch hφ_g0).symm).hom.app (pt Dd₁.left))),
    ← Functor.map_comp, hMapIso_inv (schemeStackMapCompIso φ_D g0 k_sch hφ_g0) (pt Dd₁.left),
    CategoryTheory.Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [hCompIso_eval B.t g0₁ r k_sch rfl]
  -- Move eZ past evalArrow using hEval_nat and finish with heZ
  rw [← Category.assoc ((coGrothendieckMapIso eZ).hom.app _)]
  have heZ_nat : (coGrothendieckMapIso eZ).hom.app
        ((Pseudofunctor.CoGrothendieck.map (schemeStackMap g0₁)).obj (pt Dd₁.left)) ≫
      evalArrow ((schemeStackMap r).vcomp B.t) g0₁ =
      evalArrow (B₁.t.vcomp p.left) g0₁ ≫ (coGrothendieckMapIso eZ).hom.app (pt B₁.T) :=
    (hEval_nat eZ g0₁).symm
  rw [heZ_nat, Category.assoc, heZ, ← hMap_evalArrow p.left B₁.t g0₁, Functor.map_comp,
    Category.assoc]
  rfl

/-- Under a flat base change of closed base-change charts and compatible arrows of deformation
spaces, there is a scheme morphism of normal cones and a Grothendieck arrow between the zero-fibre
chart points commuting with the inclusions into the deformation spaces. -/
theorem exists_arrow_normalCone_baseChange
    {W Z W₁ Z₁ Dtot Dtot₁ D0 D0₁ : StackInGroupoids.{u}}
    {w : StackInGroupoids.Hom W Z} {w₁ : StackInGroupoids.Hom W₁ Z₁}
    {inc : StackInGroupoids.Hom D0 Dtot} {inc₁ : StackInGroupoids.Hom D0₁ Dtot₁}
    (hinc : IsClosedImmersion inc)
    {m : StackInGroupoids.Hom Dtot₁ Dtot} {c : StackInGroupoids.Hom D0₁ D0}
    (η : @Iso (D0₁.toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D0₁.toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from c.vcomp inc)
      (show D0₁.toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from inc₁.vcomp m))
    (B₁ : ClosedBaseChangeChart w₁) (B : ClosedBaseChangeChart w)
    {gW_base : B₁.u.base ⟶ B.u.base} {gZ_base : B₁.T ⟶ B.T} [Flat gZ_base]
    (sqB : IsPullback B₁.immersion gW_base gZ_base B.immersion)
    (s₁ : (Over.mk B₁.immersion.normalConeToBase).left ⟶
      (Scheme.IdealSheafData.deformationSpace B₁.immersion.ker).left)
    (hs₁ : IsCanonicalDeformationSpecialFibre B₁.immersion s₁)
    (s : (Over.mk B.immersion.normalConeToBase).left ⟶
      (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left)
    (hs : IsCanonicalDeformationSpecialFibre B.immersion s)
    (φ_D : (Scheme.IdealSheafData.deformationSpace B₁.immersion.ker).left ⟶
      (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left)
    (hφ_D : φ_D ≫ (Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom =
      (Scheme.IdealSheafData.deformationSpace B₁.immersion.ker).hom ≫
        AffineSpace.map PUnit.{u + 1} gZ_base)
    (dB₁ : StackInGroupoids.Hom
      (schemeStack (Scheme.IdealSheafData.deformationSpace B₁.immersion.ker).left) Dtot₁)
    (dB : StackInGroupoids.Hom
      (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left) Dtot)
    (m_D : (Pseudofunctor.CoGrothendieck.map m).obj (schemePointObject dB₁) ⟶
      schemePointObject dB)
    (hm_D : m_D.base = φ_D)
    (cB₁ : StackInGroupoids.Hom (schemeStack (Over.mk B₁.immersion.normalConeToBase).left) D0₁)
    (cB : StackInGroupoids.Hom (schemeStack (Over.mk B.immersion.normalConeToBase).left) D0)
    (θ₁ : @Iso ((schemeStack (Over.mk B₁.immersion.normalConeToBase).left).toSchPseudofunctor ⟶
        Dtot₁.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (show _ ⟶ _ from cB₁.vcomp inc₁)
      (show _ ⟶ _ from (schemeStackMap s₁).vcomp dB₁))
    (θ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶
        Dtot.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (show _ ⟶ _ from cB.vcomp inc)
      (show _ ⟶ _ from (schemeStackMap s).vcomp dB))
    (δ₁ : (Pseudofunctor.CoGrothendieck.map inc₁).obj (schemePointObject cB₁) ⟶
      schemePointObject dB₁)
    (hδ₁ : δ₁ = (coGrothendieckMapIso θ₁).hom.app
        ⟨(Over.mk B₁.immersion.normalConeToBase).left, homPoint (𝟙 _)⟩ ≫ evalArrow dB₁ s₁)
    (δ : (Pseudofunctor.CoGrothendieck.map inc).obj (schemePointObject cB) ⟶
      schemePointObject dB)
    (hδ : δ = (coGrothendieckMapIso θ).hom.app
        ⟨(Over.mk B.immersion.normalConeToBase).left, homPoint (𝟙 _)⟩ ≫ evalArrow dB s) :
    ∃ (φ_C : (Over.mk B₁.immersion.normalConeToBase).left ⟶
        (Over.mk B.immersion.normalConeToBase).left)
      (m_C : (Pseudofunctor.CoGrothendieck.map c).obj (schemePointObject cB₁) ⟶
        schemePointObject cB),
      φ_C ≫ B.immersion.normalConeToBase = B₁.immersion.normalConeToBase ≫ gW_base ∧
      φ_C ≫ s = s₁ ≫ φ_D ∧
      m_C.base = φ_C ∧
      (Pseudofunctor.CoGrothendieck.map inc).map m_C ≫ δ =
        (coGrothendieckMapIso η).hom.app (schemePointObject cB₁) ≫
          (Pseudofunctor.CoGrothendieck.map m).map δ₁ ≫ m_D := by
  let C₁ := (Over.mk B₁.immersion.normalConeToBase).left
  let C := (Over.mk B.immersion.normalConeToBase).left
  let Dd₁ := (Scheme.IdealSheafData.deformationSpace B₁.immersion.ker).left
  let Dd := (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left
  obtain ⟨φ_C_over, -, hφ_C_hp⟩ := exists_normalCone_flat_comparison sqB
  have hsp : IsPullback s (B.immersion.normalConeToBase ≫ B.immersion)
      (Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom
      (AffineSpace.homOfVector (𝟙 B.T) fun _ => 0) :=
    isCanonicalDeformationSpecialFibre_isPullback B.immersion s hs
  have hφ_C_s : φ_C_over.left ≫ s = s₁ ≫ φ_D :=
    canonicalSpecialFibre_flat_comparison sqB φ_C_over hφ_C_hp φ_D hφ_D s hs hsp s₁ hs₁
  let φ_C : C₁ ⟶ C := φ_C_over.left
  have hφ_C_base : φ_C ≫ B.immersion.normalConeToBase = B₁.immersion.normalConeToBase ≫ gW_base :=
    Over.w φ_C_over
  -- Lift m_D to a 2-iso ψ_D : dB₁.vcomp m ≅ (schemeStackMap φ_D).vcomp dB
  obtain ⟨ψ_D, hψ_D⟩ := exists_iso_pointArrow_eval
    (D := Dtot) (P := Dd₁) (U := Dd) (j := dB₁.vcomp m) (j' := dB) m_D φ_D hm_D
  -- Build the 2-iso between (cB₁.vcomp c).vcomp inc and ((schemeStackMap φ_C).vcomp cB).vcomp inc
  let k_sch : C₁ ⟶ Dd := s₁ ≫ φ_D
  let j1 : @Iso ((schemeStack C₁).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((cB₁.vcomp c).vcomp inc) (cB₁.vcomp (c.vcomp inc)) :=
    eqToIso (strongTrans_vcomp_assoc cB₁ c inc)
  let j2 : @Iso ((schemeStack C₁).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (cB₁.vcomp (c.vcomp inc)) (cB₁.vcomp (inc₁.vcomp m)) :=
    @Bicategory.whiskerLeftIso SchPseudofunctor _ (schemeStack C₁).toSchPseudofunctor
      D0₁.toSchPseudofunctor Dtot.toSchPseudofunctor cB₁ _ _ η
  let j3 : @Iso ((schemeStack C₁).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (cB₁.vcomp (inc₁.vcomp m)) ((cB₁.vcomp inc₁).vcomp m) :=
    eqToIso (strongTrans_vcomp_assoc cB₁ inc₁ m).symm
  let j4 : @Iso ((schemeStack C₁).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((cB₁.vcomp inc₁).vcomp m)
      (((schemeStackMap s₁).vcomp dB₁).vcomp m) :=
    @Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack C₁).toSchPseudofunctor
      Dtot₁.toSchPseudofunctor Dtot.toSchPseudofunctor _ _ θ₁ m
  let j5 : @Iso ((schemeStack C₁).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (((schemeStackMap s₁).vcomp dB₁).vcomp m)
      ((schemeStackMap s₁).vcomp (dB₁.vcomp m)) :=
    eqToIso (strongTrans_vcomp_assoc (schemeStackMap s₁) dB₁ m)
  let j6 : @Iso ((schemeStack C₁).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((schemeStackMap s₁).vcomp (dB₁.vcomp m))
      ((schemeStackMap s₁).vcomp ((schemeStackMap φ_D).vcomp dB)) :=
    @Bicategory.whiskerLeftIso SchPseudofunctor _ (schemeStack C₁).toSchPseudofunctor
      (schemeStack Dd₁).toSchPseudofunctor Dtot.toSchPseudofunctor (schemeStackMap s₁) _ _ ψ_D
  let j7 : @Iso ((schemeStack C₁).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap s₁).vcomp ((schemeStackMap φ_D).vcomp dB))
      (((schemeStackMap s₁).vcomp (schemeStackMap φ_D)).vcomp dB) :=
    eqToIso (strongTrans_vcomp_assoc (schemeStackMap s₁) (schemeStackMap φ_D) dB).symm
  let j8 : @Iso ((schemeStack C₁).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (((schemeStackMap s₁).vcomp (schemeStackMap φ_D)).vcomp dB)
      ((schemeStackMap k_sch).vcomp dB) :=
    @Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack C₁).toSchPseudofunctor
      (schemeStack Dd).toSchPseudofunctor Dtot.toSchPseudofunctor _ _
      (schemeStackMapCompIso s₁ φ_D k_sch rfl) dB
  let j9 : @Iso ((schemeStack C₁).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((schemeStackMap k_sch).vcomp dB)
      (((schemeStackMap φ_C).vcomp (schemeStackMap s)).vcomp dB) :=
    @Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack C₁).toSchPseudofunctor
      (schemeStack Dd).toSchPseudofunctor Dtot.toSchPseudofunctor _ _
      (schemeStackMapCompIso φ_C s k_sch hφ_C_s).symm dB
  let j10 : @Iso ((schemeStack C₁).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (((schemeStackMap φ_C).vcomp (schemeStackMap s)).vcomp dB)
      ((schemeStackMap φ_C).vcomp ((schemeStackMap s).vcomp dB)) :=
    eqToIso (strongTrans_vcomp_assoc (schemeStackMap φ_C) (schemeStackMap s) dB)
  let j11 : @Iso ((schemeStack C₁).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap φ_C).vcomp ((schemeStackMap s).vcomp dB))
      ((schemeStackMap φ_C).vcomp (cB.vcomp inc)) :=
    @Bicategory.whiskerLeftIso SchPseudofunctor _ (schemeStack C₁).toSchPseudofunctor
      (schemeStack C).toSchPseudofunctor Dtot.toSchPseudofunctor (schemeStackMap φ_C) _ _ θ.symm
  let j12 : @Iso ((schemeStack C₁).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap φ_C).vcomp (cB.vcomp inc))
      (((schemeStackMap φ_C).vcomp cB).vcomp inc) :=
    eqToIso (strongTrans_vcomp_assoc (schemeStackMap φ_C) cB inc).symm
  let ζ := j1 ≪≫ j2 ≪≫ j3 ≪≫ j4 ≪≫ j5 ≪≫ j6 ≪≫ j7 ≪≫ j8 ≪≫ j9 ≪≫ j10 ≪≫ j11 ≪≫ j12
  obtain ⟨ψ_C, hψ_C⟩ := exists_iso_of_whiskerRight_iso_schemeStack inc
    (fun S => isClosedImmersion_fibrewise_fullyFaithful inc hinc S) ζ
  let pt : ∀ (P : Scheme.{u}), (schemeStack P).toSchPseudofunctor.CoGrothendieck :=
    fun P => ⟨P, homPoint (𝟙 P)⟩
  let m_C : (Pseudofunctor.CoGrothendieck.map c).obj (schemePointObject cB₁) ⟶
      schemePointObject cB :=
    (coGrothendieckMapIso ψ_C).hom.app (pt C₁) ≫ evalArrow cB φ_C
  have hm_C_base : m_C.base = φ_C := by
    simp only [m_C, Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      coGrothendieckMapIso_hom_app, Pseudofunctor.CoGrothendieck.ι_map_base, evalArrow_base]
    exact Category.id_comp φ_C
  refine ⟨φ_C, m_C, hφ_C_base, hφ_C_s, hm_C_base, ?_⟩
  have hMapIso_trans : ∀ {X : StackInGroupoids.{u}} {T : Scheme.{u}}
      {a b c' : StackInGroupoids.Hom (schemeStack T) X}
      (e1 : @Iso ((schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory a b)
      (e2 : @Iso ((schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory b c')
      (x : (schemeStack T).toSchPseudofunctor.CoGrothendieck),
      (coGrothendieckMapIso (e1 ≪≫ e2)).hom.app x =
        (coGrothendieckMapIso e1).hom.app x ≫ (coGrothendieckMapIso e2).hom.app x := by
    intro X T a b c' e1 e2 x
    rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app,
      Iso.trans_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      CategoryTheory.Cat.Hom.toNatTrans_comp]
    simp only [CategoryTheory.NatTrans.comp_app]
    rw [Functor.map_comp]
  have hMapIso_inv : ∀ {X : StackInGroupoids.{u}} {T : Scheme.{u}}
      {a b : StackInGroupoids.Hom (schemeStack T) X}
      (e : @Iso ((schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory a b)
      (x : (schemeStack T).toSchPseudofunctor.CoGrothendieck),
      (coGrothendieckMapIso e.symm).hom.app x = (coGrothendieckMapIso e).inv.app x := by
    intro X T a b e x
    have hc : (coGrothendieckMapIso e).hom.app x ≫ (coGrothendieckMapIso e.symm).hom.app x = 𝟙 _ := by
      rw [← hMapIso_trans e e.symm x]
      have he : e ≪≫ e.symm = @Iso.refl ((schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory a := by
        apply @CategoryTheory.Iso.ext ((schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory _ _ _ _
        simp
      rw [he, coGrothendieckMapIso_hom_app]
      simp only [Iso.refl_hom, Pseudofunctor.StrongTrans.homCategory_id_as_app,
        CategoryTheory.Cat.Hom₂.id_app]
      exact (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor x.base).map_id _
    simpa using CategoryTheory.IsIso.eq_inv_of_hom_inv_id hc
  have hMapIso_eqToIso : ∀ {F G : SchPseudofunctor.{u}}
      {a b : Pseudofunctor.StrongTrans F G} (he : a = b) (x : Pseudofunctor.CoGrothendieck F),
      (coGrothendieckMapIso
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory a b he)).hom.app x =
        eqToHom (congrArg (fun k => (Pseudofunctor.CoGrothendieck.map k).obj x) he) := by
    intro F G a b he x
    subst he
    change (coGrothendieckMapIso
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory a a rfl)).hom.app x =
      eqToHom (rfl : (Pseudofunctor.CoGrothendieck.map a).obj x =
        (Pseudofunctor.CoGrothendieck.map a).obj x)
    rw [eqToIso_refl, eqToHom_refl, coGrothendieckMapIso_hom_app]
    simp only [Iso.refl_hom, Pseudofunctor.StrongTrans.homCategory_id_as_app,
      CategoryTheory.Cat.Hom₂.id_app]
    exact (Pseudofunctor.CoGrothendieck.ι G x.base).map_id _
  have hAssoc_eval : ∀ {X Y Z' Q : StackInGroupoids.{u}}
      (f : StackInGroupoids.Hom X Y) (g : StackInGroupoids.Hom Y Z') (k : StackInGroupoids.Hom Z' Q)
      (x : X.toSchPseudofunctor.CoGrothendieck),
      (coGrothendieckMapIso
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory
          ((f.vcomp g).vcomp k) (f.vcomp (g.vcomp k))
          (strongTrans_vcomp_assoc f g k))).hom.app x =
        𝟙 ((Pseudofunctor.CoGrothendieck.map ((f.vcomp g).vcomp k)).obj x) := by
    intro X Y Z' Q f g k x; rw [hMapIso_eqToIso]; exact eqToHom_refl _ _
  have hAssoc_symm_eval : ∀ {X Y Z' Q : StackInGroupoids.{u}}
      (f : StackInGroupoids.Hom X Y) (g : StackInGroupoids.Hom Y Z') (k : StackInGroupoids.Hom Z' Q)
      (x : X.toSchPseudofunctor.CoGrothendieck),
      (coGrothendieckMapIso
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory
          (f.vcomp (g.vcomp k)) ((f.vcomp g).vcomp k)
          (strongTrans_vcomp_assoc f g k).symm)).hom.app x =
        𝟙 ((Pseudofunctor.CoGrothendieck.map (f.vcomp (g.vcomp k))).obj x) := by
    intro X Y Z' Q f g k x; rw [hMapIso_eqToIso]; exact eqToHom_refl _ _
  have hWhiskerR : ∀ {C' : Scheme.{u}} {X Y : StackInGroupoids.{u}}
      (q : StackInGroupoids.Hom X Y) {f g : StackInGroupoids.Hom (schemeStack C') X}
      (e : @Iso ((schemeStack C').toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory f g)
      (x : (schemeStack C').toSchPseudofunctor.CoGrothendieck),
      (Pseudofunctor.CoGrothendieck.map q).map ((coGrothendieckMapIso e).hom.app x) =
        (coGrothendieckMapIso
          (@Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack C').toSchPseudofunctor
            X.toSchPseudofunctor Y.toSchPseudofunctor f g e q)).hom.app x := by
    intro C' X Y q f g e x
    rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app,
      Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι,
      Bicategory.whiskerRightIso_hom, Pseudofunctor.StrongTrans.whiskerRight_as_app,
      CategoryTheory.Cat.whiskerRight_app]
  have hWhiskerL : ∀ {C' : Scheme.{u}} {D' Q : StackInGroupoids.{u}}
      {a b : StackInGroupoids.Hom D' Q} (f : StackInGroupoids.Hom (schemeStack C') D')
      (e : @Iso (D'.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory a b)
      (x : (schemeStack C').toSchPseudofunctor.CoGrothendieck),
      (coGrothendieckMapIso
        (@Bicategory.whiskerLeftIso SchPseudofunctor _ (schemeStack C').toSchPseudofunctor
          D'.toSchPseudofunctor Q.toSchPseudofunctor f a b e)).hom.app x =
        (coGrothendieckMapIso e).hom.app ((Pseudofunctor.CoGrothendieck.map f).obj x) := by
    intro C' D' Q a b f e x
    rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app,
      Bicategory.whiskerLeftIso_hom, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      CategoryTheory.Cat.whiskerLeft_app]
    rfl
  have hMap_evalArrow := @map_evalArrow
  have hEval_nat := @evalArrow_naturality
  have hCompIso_eval := @compIso_evalArrow
  -- Evaluate LHS
  dsimp only [m_C]
  rw [Functor.map_comp, Category.assoc, hWhiskerR inc ψ_C (pt C₁)]
  have hψ_eq : (coGrothendieckMapIso
      (@Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack C₁).toSchPseudofunctor
        D0.toSchPseudofunctor Dtot.toSchPseudofunctor _ _ ψ_C inc)).hom.app (pt C₁) =
      (coGrothendieckMapIso ζ).hom.app (pt C₁) := by
    rw [hψ_C]
  rw [hψ_eq, hδ, hδ₁, hMap_evalArrow inc cB φ_C,
    ← Category.assoc (evalArrow (cB.vcomp inc) φ_C), hEval_nat θ φ_C, Category.assoc]
  dsimp only [ζ]
  simp only [hMapIso_trans, Category.assoc]
  rw [hAssoc_eval cB₁ c inc (pt C₁), hAssoc_symm_eval cB₁ inc₁ m (pt C₁),
    hAssoc_eval (schemeStackMap s₁) dB₁ m (pt C₁),
    hAssoc_symm_eval (schemeStackMap s₁) (schemeStackMap φ_D) dB (pt C₁),
    hAssoc_eval (schemeStackMap φ_C) (schemeStackMap s) dB (pt C₁),
    hAssoc_symm_eval (schemeStackMap φ_C) cB inc (pt C₁),
    hWhiskerL cB₁ η (pt C₁), ← hWhiskerR m θ₁ (pt C₁),
    hWhiskerL (schemeStackMap s₁) ψ_D (pt C₁),
    ← hWhiskerR dB (schemeStackMapCompIso s₁ φ_D k_sch rfl) (pt C₁),
    ← hWhiskerR dB (schemeStackMapCompIso φ_C s k_sch hφ_C_s).symm (pt C₁),
    hWhiskerL (schemeStackMap φ_C) θ.symm (pt C₁)]
  repeat erw [Category.id_comp]
  have hθ_cancel : (coGrothendieckMapIso θ.symm).hom.app
        ((Pseudofunctor.CoGrothendieck.map (schemeStackMap φ_C)).obj (pt C₁)) ≫
      (coGrothendieckMapIso θ).hom.app (⟨C₁, homPoint φ_C⟩ :
        (schemeStack C).toSchPseudofunctor.CoGrothendieck) = 𝟙 _ := by
    rw [hMapIso_inv θ]
    exact (coGrothendieckMapIso θ).inv_hom_id_app _
  rw [← Category.assoc ((coGrothendieckMapIso θ.symm).hom.app _), hθ_cancel, Category.id_comp]
  rw [← hCompIso_eval dB φ_C s k_sch hφ_C_s]
  rw [← Category.assoc ((Pseudofunctor.CoGrothendieck.map dB).map
        ((coGrothendieckMapIso (schemeStackMapCompIso φ_C s k_sch hφ_C_s).symm).hom.app (pt C₁))),
    ← Functor.map_comp, hMapIso_inv (schemeStackMapCompIso φ_C s k_sch hφ_C_s) (pt C₁),
    CategoryTheory.Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [hCompIso_eval dB s₁ φ_D k_sch rfl]
  rw [← Category.assoc ((coGrothendieckMapIso ψ_D).hom.app _)]
  have hψD_nat : (coGrothendieckMapIso ψ_D).hom.app
        ((Pseudofunctor.CoGrothendieck.map (schemeStackMap s₁)).obj (pt C₁)) ≫
      evalArrow ((schemeStackMap φ_D).vcomp dB) s₁ =
      evalArrow (dB₁.vcomp m) s₁ ≫ (coGrothendieckMapIso ψ_D).hom.app (pt Dd₁) :=
    (hEval_nat ψ_D s₁).symm
  rw [hψD_nat, Category.assoc, hψ_D, ← hMap_evalArrow m dB₁ s₁, Functor.map_comp, Category.assoc]
  rfl

end HodgeAtoms.Stack
