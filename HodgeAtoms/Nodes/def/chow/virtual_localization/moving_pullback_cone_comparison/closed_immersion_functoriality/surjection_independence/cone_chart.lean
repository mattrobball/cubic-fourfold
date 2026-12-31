module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import HodgeAtoms.Nodes.«def».chow.deformation_space.rigidity
import HodgeAtoms.Nodes.«def».chow.deformation_space.local_comparison
import HodgeAtoms.Nodes.«def».chow.deformation_space.zero_section
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat_helpers.scheme_deformation_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.chart_data
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.chart_morphism
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.cone_section
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.cone_terminal
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.section_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf

/-!
# Charts of a deformation space and of its zero fibre are base changes
-/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The only endomorphism of a deformation space over the scheme and the parameter line is the
identity. -/
theorem deformationSpace_endo_eq_id {T : Scheme.{u}} (I : T.IdealSheafData)
    (f : (Scheme.IdealSheafData.deformationSpace I).left ⟶
      (Scheme.IdealSheafData.deformationSpace I).left)
    (h : f ≫ (Scheme.IdealSheafData.deformationSpace I).hom =
      (Scheme.IdealSheafData.deformationSpace I).hom) : f = 𝟙 _ := by
  refine Scheme.IdealSheafData.deformationSpace_hom_ext I f (𝟙 _) (h.trans (Category.id_comp _).symm)
    fun x => ?_
  rw [h]
  exact Scheme.IdealSheafData.isSMulRegular_deformationSpace_parameter I x

/-- **Charts of a deformation space are base changes.** Let `dB` be a chart of the deformation space `D` over
an étale chart `B`, compatible with the parameter. Every arrow from the image of `dB` to the chart of the
ambient stack whose base is the projection is terminal. -/
theorem isTerminal_deformationChart_arrow {B₀ : Scheme.{u}} {W Z : StackOver B₀}
    {w : StackOver.Hom W Z} (D : StackDeformationSpace w) (B : ClosedBaseChangeChart w.left)
    (dB : StackInGroupoids.Hom (schemeStack (Scheme.IdealSheafData.deformationSpace
      B.immersion.ker).left) D.total.X)
    (cart : IsTwoCartesian dB (schemeStackMap ((Scheme.IdealSheafData.deformationSpace
      B.immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))) D.projection.left B.t)
    {b : B.T ⟶ B₀}
    (par : dB.vcomp D.parameter = schemeStackMap ((Scheme.IdealSheafData.deformationSpace
      B.immersion.ker).hom ≫ AffineSpace.map PUnit.{u + 1} b))
    (c : (map D.projection.left).obj (schemePointObject dB) ⟶ schemePointObject B.t)
    (hc : c.base = (Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
      (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)) :
    Nonempty (IsTerminal (CostructuredArrow.mk c)) := by
  let DJ := Scheme.IdealSheafData.deformationSpace B.immersion.ker
  obtain ⟨c₀, hc₀, t₀⟩ := cart.exists_terminal_arrow
  obtain ⟨ξ, hξ, -⟩ := (terminal_arrow_iff c₀).1 t₀ _ c
  let f : DJ.left ⟶ DJ.left := ξ.base
  obtain ⟨pt, hpt, hpt₁, -⟩ := exists_parameter_points D.parameter
  have hf : f = 𝟙 DJ.left := by
    refine deformationSpace_endo_eq_id _ f (AffineSpace.hom_ext ?_ fun i => ?_)
    · have h₁ : f ≫ (show DJ.left ⟶ B.T from c₀.base) = (show DJ.left ⟶ B.T from c.base) :=
        congrArg (fun k => k.base) hξ
      have h₂ : (show DJ.left ⟶ B.T from c₀.base) = DJ.hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T) := hc₀
      have h₃ : (show DJ.left ⟶ B.T from c.base) = DJ.hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T) := hc
      rw [Category.assoc, ← h₂, h₁, h₃, h₂]
    · have h₁ : f ≫ DJ.hom ≫ AffineSpace.map PUnit.{u + 1} b = DJ.hom ≫ AffineSpace.map PUnit.{u + 1} b := by
        rw [← hpt₁ dB _ par]
        exact hpt ξ
      have h₂ := congrArg (fun k => k.appTop (AffineSpace.coord B₀ i)) h₁
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord] at h₂
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      exact h₂
  -- `ξ` is invertible
  obtain ⟨ξ', hξ'b, hξ'⟩ := StackBigFlatSite.factor_over D.total.X.toSchPseudofunctor D.total.X.isGroupoid
    (𝟙 (schemePointObject dB)) ξ (𝟙 _) ((Category.id_comp _).trans hf)
  have hξξ' : ξ ≫ ξ' = 𝟙 _ := by
    refine eq_of_comp_eq_of_base_eq D.total.X.toSchPseudofunctor D.total.X.isGroupoid _ _ ξ ?_ ?_
    · exact (congrArg₂ (fun (a a' : DJ.left ⟶ DJ.left) => a ≫ a') hf hξ'b).trans (Category.id_comp _)
    · rw [Category.assoc, hξ', Category.comp_id, Category.id_comp]
  have hcomp : (map D.projection.left).map ξ' ≫ c = c₀ := by
    rw [← hξ, ← Category.assoc, ← Functor.map_comp, hξ']
    exact (congrArg (· ≫ c₀) ((map D.projection.left).map_id (schemePointObject dB))).trans
      (Category.id_comp c₀)
  refine (terminal_arrow_iff c).2 fun d γ => ?_
  obtain ⟨δ, hδ, hu⟩ := (terminal_arrow_iff c₀).1 t₀ d γ
  refine ⟨δ ≫ ξ', ?_, fun δ' hδ' => ?_⟩
  · dsimp only
    rw [Functor.map_comp, Category.assoc, hcomp, hδ]
  · have h₁ : δ' ≫ ξ = δ := hu _ (by
      dsimp only
      rw [Functor.map_comp, Category.assoc, hξ]
      exact hδ')
    rw [← h₁, Category.assoc, hξξ', Category.comp_id]

/-- **Charts of the zero fibre are base changes.** Let `cB` be a chart of the zero fibre of a deformation
space over an étale chart `B`, given by the normal cone. An arrow from its image to the chart of the
centre which is given by arrows of the chart in the deformation space and of the projection is terminal. -/
theorem isTerminal_zeroChart_arrow {B₀ : Scheme.{u}} {W Z : StackOver B₀}
    {w : StackOver.Hom W Z} (D : StackDeformationSpace w) (B : ClosedBaseChangeChart w.left)
    (dB : StackInGroupoids.Hom (schemeStack (Scheme.IdealSheafData.deformationSpace
      B.immersion.ker).left) D.total.X)
    (cart : IsTwoCartesian dB (schemeStackMap ((Scheme.IdealSheafData.deformationSpace
      B.immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))) D.projection.left B.t)
    {b : B.T ⟶ B₀}
    (par : dB.vcomp D.parameter = schemeStackMap ((Scheme.IdealSheafData.deformationSpace
      B.immersion.ker).hom ≫ AffineSpace.map PUnit.{u + 1} b))
    (c : (map D.projection.left).obj (schemePointObject dB) ⟶ schemePointObject B.t)
    (hc : c.base = (Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
      (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))
    (s : (Over.mk B.immersion.normalConeToBase).left ⟶
      (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left)
    (hs : IsCanonicalDeformationSpecialFibre B.immersion s)
    (hcomm : @Iso ((D.zero.toStackOver D.total).X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (D.zeroProjection.left.vcomp w.left)
      ((D.zero.inclusionOver D.total).left.vcomp D.projection.left))
    {y : (D.zero.toStackOver D.total).X.toSchPseudofunctor.obj
      ⟨op (Over.mk B.immersion.normalConeToBase).left⟩}
    (δ : (map (D.zero.inclusionOver D.total).left).obj
      (⟨_, y⟩ : (D.zero.toStackOver D.total).X.toSchPseudofunctor.CoGrothendieck) ⟶
        schemePointObject dB) (hδ : δ.base = s)
    (m : (map D.zeroProjection.left).obj
      (⟨_, y⟩ : (D.zero.toStackOver D.total).X.toSchPseudofunctor.CoGrothendieck) ⟶ B.u)
    (hm : (map w.left).map m ≫ B.arrow =
      (coGrothendieckMapIso hcomm).hom.app ⟨_, y⟩ ≫ (map D.projection.left).map δ ≫ c) :
    Nonempty (IsTerminal (CostructuredArrow.mk m)) := by
  obtain ⟨θ, hθ⟩ := exists_iso_map_comp D.zeroProjection.left w.left
    (D.zero.inclusionOver D.total).left D.projection.left hcomm
  have hθ_eq : ∀ z, θ.hom.app z = (coGrothendieckMapIso hcomm).hom.app z := fun z =>
    (hθ z).trans (coGrothendieckMapIso_hom_app hcomm z).symm
  obtain ⟨pt, hpt, hpt₁, hpt₂⟩ := exists_parameter_points D.parameter
  obtain ⟨pc⟩ := D.zero_isFibre.twoCell
  have hsp := isCanonicalDeformationSpecialFibre_isPullback B.immersion s hs
  refine isTerminal_coneChart_arrow θ B.arrow B.cartesian c
    (isTerminal_deformationChart_arrow D B dB cart par c hc) δ ?_ m (by rw [hθ_eq]; exact hm)
  refine isTerminal_arrow_of_isClosedImmersion D.zero.isClosedImmersion δ
    (hδ.symm ▸ mono_of_isPullback_zeroSection hsp) fun e₁ ε => ?_
  obtain ⟨g, hg⟩ := hpt₂ (D.zero.inclusionOver D.total).left (D.zero.toStackOver D.total).toBase _ ⟨pc⟩ e₁
  obtain ⟨v, hv⟩ := exists_factor_special_fibre B.immersion _ s hsp ε.base g
    (((congrArg (ε.base ≫ ·) (hpt₁ dB _ par)).symm.trans (hpt ε)).trans hg)
  exact ⟨v, (congrArg (v ≫ ·) hδ).trans hv⟩

end HodgeAtoms.Stack
