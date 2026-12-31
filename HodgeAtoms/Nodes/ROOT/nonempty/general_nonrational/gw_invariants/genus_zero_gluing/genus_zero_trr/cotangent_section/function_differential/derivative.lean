module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.stack_section_cotangent_module
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.Basic.Complex.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_scheme_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_differential_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.etale_differentials
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.relative_differential_base_change
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
local notation "S₀" => Spec (CommRingCat.of ℂ)
/-- The affine line over the complex numbers. -/
local notation "𝔸" => Spec (CommRingCat.of (Polynomial ℂ))
/-- The affine line over the complex numbers, as a scheme over its base. -/
local notation "a₀" => Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))
local notation "dm" => schemeStack_isDeligneMumford
local notation "sm" => HodgeAtoms.schemeStackMap
set_option quotPrecheck false
/-- The value of a map of stacks at an object. -/
local notation "val(" f "," T "," x ")" => (Pseudofunctor.StrongTrans.app f ⟨op T⟩).toFunctor.obj x
/-- An isomorphism of two maps of stacks. -/
local notation "Cell(" X "," Z ";" f "," g ")" => @Iso (StackInGroupoids.toSchPseudofunctor X ⟶
  StackInGroupoids.toSchPseudofunctor Z) Pseudofunctor.StrongTrans.homCategory f g
attribute [local instance] CategoryTheory.uliftCategory
local notation "assoc" => Bicategory.associator (B := SchPseudofunctor.{0})
local notation "wl" => Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
local notation "wr" => Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
theorem naturalFunction_chartDerivative {A P M : StackInGroupoids.{0}}
    (hA : IsDeligneMumford A) (hP : IsDeligneMumford P) (hM : IsDeligneMumford M)
    (π : StackInGroupoids.Hom P M) (i : StackInGroupoids.Hom A P)
    (hi : IsRepresentableWith (HoldsViaSome @Etale) i)
    {S C N : Scheme.{0}} (p : C ⟶ S) (q : StackInGroupoids.Hom (schemeStack S) M)
    (v : StackInGroupoids.Hom (schemeStack C) P) (hv : IsTwoCartesian v (sm p) π q)
    (j : N ⟶ C) [IsOpenImmersion j] (z : StackInGroupoids.Hom (schemeStack N) A)
    (η : Cell(schemeStack N,P;z.vcomp i,(sm j).vcomp v))
    (δ : Cell(schemeStack N,M;z.vcomp (i.vcomp π),(sm (j ≫ p)).vcomp q)) :
    ∃ D, DmRelativeDifferentialOnSections hM hA (dm S) (dm N) (i.vcomp π) (sm (j ≫ p)) z D ∧
      IsIso D := by
  obtain ⟨dv,hdv,hv'⟩ := dmRelativeDifferentialBaseChange hM hP (dm S) (dm C) π (sm p) q v hv
  obtain ⟨dj,hdj,hj⟩ := forgettingCartier_etale_square p (j ≫ p) (𝟙 S) j (by simp)
  obtain ⟨di,hdi,hi'⟩ := dmRelativeDifferential_etale hM hP hA π (i.vcomp π) i hi
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (i.vcomp π)).symm
  obtain ⟨dz,hdz,-⟩ := dmRelativeDifferentialOnSquare hM hA (dm S) (dm N)
    (i.vcomp π) (sm (j ≫ p)) z q δ
  obtain ⟨e⟩ := forgettingCartier_differential_composite (dm S) (dm S) hM (dm N) (dm C) hP
    (sm (j ≫ p)) (sm p) hM hA (i.vcomp π) π η.symm
    (wr η.symm π ≪≫ assoc z i π ≪≫ δ) hdj hdv hdz hdi
  exact ⟨dz,hdz,(Arrow.isIso_iff_isIso_of_isIso e.hom).mp inferInstance⟩
end HodgeAtoms.Stack
