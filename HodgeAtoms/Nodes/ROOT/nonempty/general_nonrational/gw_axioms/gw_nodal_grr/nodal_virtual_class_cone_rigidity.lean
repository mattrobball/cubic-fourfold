module

public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat_helpers.scheme_deformation_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.flat_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.zero_fibre_flat
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.parameter_flat
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_morphism_identifies.exists_iso_lift_of_fibrewiseFF
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The canonical special fibre map is independent of the chosen chart witness. -/
theorem IsCanonicalDeformationSpecialFibre.unique {U T : Scheme.{u}} (i : U ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i]
    {s s' : (Over.mk i.normalConeToBase).left ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left}
    (hs : IsCanonicalDeformationSpecialFibre i s)
    (hs' : IsCanonicalDeformationSpecialFibre i s') : s = s' := by
  have sq : IsPullback i (𝟙 U) (𝟙 T) i := (IsPullback.id_horiz i).flip
  obtain ⟨p, _, hp⟩ := exists_normalCone_flat_comparison sq
  have hm : 𝟙 (Scheme.IdealSheafData.deformationSpace i.ker).left ≫
      (Scheme.IdealSheafData.deformationSpace i.ker).hom =
      (Scheme.IdealSheafData.deformationSpace i.ker).hom ≫ AffineSpace.map PUnit.{u + 1} (𝟙 T) := by
    rw [Category.id_comp]
    refine AffineSpace.hom_ext ?_ fun k => ?_
    · rw [Category.assoc, AffineSpace.map_over, Category.comp_id]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord]
  have hpb := isCanonicalDeformationSpecialFibre_isPullback i s hs
  have h := canonicalSpecialFibre_flat_comparison sq p hp (𝟙 _) hm s hs hpb s hs
  have h' := canonicalSpecialFibre_flat_comparison sq p hp (𝟙 _) hm s hs hpb s' hs'
  exact (Category.comp_id s).symm.trans (h.symm.trans (h'.trans (Category.comp_id s')))

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    Pseudofunctor.StrongTrans.homCategory a b

/-- The cone comparison identifies the two cone charts on a common scheme
immersion, even when the two stack centres are different presentations. -/
theorem StackDeformationSpace.coneChart_iso {k : Type u} [Field k]
    {W W' Z : StackOver (Spec (CommRingCat.of k))}
    {w : StackOver.Hom W Z} {w' : StackOver.Hom W' Z}
    (D : StackDeformationSpace w) (D' : StackDeformationSpace w')
    (hZ : IsSeparatedDMFiniteType Z) (m : StackOver.Hom D.total D'.total)
    (c : StackOver.Hom (D.zero.toStackOver D.total) (D'.zero.toStackOver D'.total))
    (hm : m.left.vcomp D'.parameter = D.parameter)
    (hproj : IsTwoCartesian m.left D.projection.left D'.projection.left
      (𝟙 Z.toOver : StackOver.Hom Z Z).left)
    (hc : IsTwoCartesian c.left (D.zero.inclusionOver D.total).left
      (D'.zero.inclusionOver D'.total).left m.left)
    {U T : Scheme.{u}} (i : U ⟶ T) [AlgebraicGeometry.IsClosedImmersion i]
    (f : T ⟶ Spec (CommRingCat.of k))
    (t : StackInGroupoids.Hom (schemeStack T) Z.X)
    (s s' : (Over.mk i.normalConeToBase).left ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left)
    (hs : IsCanonicalDeformationSpecialFibre i s)
    (hs' : IsCanonicalDeformationSpecialFibre i s')
    (b : StackInGroupoids.Hom (schemeStack (Scheme.IdealSheafData.deformationSpace i.ker).left) D.total.X)
    (b' : StackInGroupoids.Hom (schemeStack (Scheme.IdealSheafData.deformationSpace i.ker).left) D'.total.X)
    (hb : IsTwoCartesian b (schemeStackMap ((Scheme.IdealSheafData.deformationSpace i.ker).hom ≫
      (𝔸(PUnit.{u + 1}; T) ↘ T))) D.projection.left t)
    (hb' : IsTwoCartesian b' (schemeStackMap ((Scheme.IdealSheafData.deformationSpace i.ker).hom ≫
      (𝔸(PUnit.{u + 1}; T) ↘ T))) D'.projection.left t)
    (hp : b.vcomp D.parameter = schemeStackMap ((Scheme.IdealSheafData.deformationSpace i.ker).hom ≫
      AffineSpace.map PUnit.{u + 1} f))
    (hp' : b'.vcomp D'.parameter = schemeStackMap ((Scheme.IdealSheafData.deformationSpace i.ker).hom ≫
      AffineSpace.map PUnit.{u + 1} f))
    (a : StackInGroupoids.Hom (schemeStack (Over.mk i.normalConeToBase).left)
      (D.zero.toStackOver D.total).X)
    (a' : StackInGroupoids.Hom (schemeStack (Over.mk i.normalConeToBase).left)
      (D'.zero.toStackOver D'.total).X)
    (ha : Nonempty (Cell(schemeStack (Over.mk i.normalConeToBase).left, D.total.X;
      a.vcomp (D.zero.inclusionOver D.total).left, (schemeStackMap s).vcomp b)))
    (ha' : Nonempty (Cell(schemeStack (Over.mk i.normalConeToBase).left, D'.total.X;
      a'.vcomp (D'.zero.inclusionOver D'.total).left, (schemeStackMap s').vcomp b'))) :
    Nonempty (Cell(schemeStack (Over.mk i.normalConeToBase).left, (D'.zero.toStackOver D'.total).X;
      a.vcomp c.left, a')) := by
  have eq := IsCanonicalDeformationSpecialFibre.unique i hs hs'
  subst s'
  obtain ⟨μ⟩ := hproj.twoCell
  obtain ⟨β⟩ := hb.twoCell
  obtain ⟨β'⟩ := hb'.twoCell
  let P : D.total.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := D.projection.left
  have μ' : Cell(D.total.X, Z.X; m.left.vcomp D'.projection.left, D.projection.left) :=
    μ ≪≫ (ρ_ P : P ≫ 𝟙 Z.X.toSchPseudofunctor ≅ P)
  have hparam := (strongTrans_vcomp_assoc b m.left D'.parameter).trans
    ((congrArg (fun x => b.vcomp x) hm).trans hp)
  have := flat_deformationSpace_affineSpaceMap f i.ker
  obtain ⟨γ, _⟩ := exists_iso_of_schemeStack_flat_parameter D' hZ _ (b.vcomp m.left) b'
    hparam hp' (eqToIso (strongTrans_vcomp_assoc b m.left D'.projection.left) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) b μ' ≪≫ β ≪≫ β'.symm)
  obtain ⟨η⟩ := hc.twoCell
  obtain ⟨α⟩ := ha
  obtain ⟨α'⟩ := ha'
  let j := (D.zero.inclusionOver D.total).left
  let j' := (D'.zero.inclusionOver D'.total).left
  have cmp : Cell(schemeStack (Over.mk i.normalConeToBase).left, D'.total.X;
      (a.vcomp c.left).vcomp j', a'.vcomp j') :=
    eqToIso (strongTrans_vcomp_assoc a c.left j') ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a η ≪≫
    eqToIso (strongTrans_vcomp_assoc a j m.left).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α m.left ≪≫
    eqToIso (strongTrans_vcomp_assoc (schemeStackMap s) b m.left) ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap s) γ ≪≫ α'.symm
  obtain ⟨ζ, _⟩ := IntrinsicConeDescent.exists_iso_lift_of_fibrewiseFF j'
    (fun S => (isClosedImmersion_fibrewise_fullyFaithful j' D'.zero.isClosedImmersion S.as.unop).symm)
    (F := a.vcomp c.left) (G := a') cmp
  exact ⟨ζ⟩

end HodgeAtoms.Stack
