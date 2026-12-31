module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import TauCeti.AlgebraicGeometry.NormalCone.Pullback
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.cone_arrow_descent
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.deformation_cone_map
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.z_chart_arrow
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.chart_data
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.cone_pullback_linear_form

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a comparison of deformation charts, choose the arrows of the bundle
and centre charts together so that their projections commute strictly. -/
theorem exists_compatible_specialFibreChartArrows
    {B : Scheme.{u}} {D D₀ Q : StackOver B}
    (hQ : IsDeligneMumford Q.X) (hsep : dmFiniteTypeProperStacks.IsSeparatedStack Q)
    (F : ClosedSubstack D.X) (F₀ : ClosedSubstack D₀.X)
    {V V₀ W : StackInGroupoids.{u}}
    {U U₀ T T₀ : Scheme.{u}} {i : U ⟶ T} {i₀ : U₀ ⟶ T₀}
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion i₀]
    {h : U ⟶ U₀} {r : T ⟶ T₀} (sq : IsPullback i h r i₀)
    (s : i.normalCone ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left)
    (s₀ : i₀.normalCone ⟶ (Scheme.IdealSheafData.deformationSpace i₀.ker).left)
    (hs : IsCanonicalDeformationSpecialFibre i s) (hs₀ : IsCanonicalDeformationSpecialFibre i₀ s₀)
    (m : (Scheme.IdealSheafData.deformationSpace i.ker).left ⟶
      (Scheme.IdealSheafData.deformationSpace i₀.ker).left)
    (hmp : m ≫ (Scheme.IdealSheafData.deformationSpace i₀.ker).hom =
      (Scheme.IdealSheafData.deformationSpace i.ker).hom ≫ AffineSpace.map PUnit.{u + 1} r)
    (a : StackInGroupoids.Hom
      (schemeStack (Scheme.IdealSheafData.deformationSpace i.ker).left) D.X)
    (a₀ : StackInGroupoids.Hom
      (schemeStack (Scheme.IdealSheafData.deformationSpace i₀.ker).left) D₀.X)
    (d : StackInGroupoids.Hom D.X D₀.X)
    (c : StackInGroupoids.Hom (schemeStack i.normalCone) F.toStack)
    (c₀ : StackInGroupoids.Hom (schemeStack i₀.normalCone) F₀.toStack)
    (e : StackInGroupoids.Hom F.toStack V) (b : StackInGroupoids.Hom V V₀)
    (n : StackInGroupoids.Hom (schemeStack i₀.normalCone) V₀)
    (f : StackInGroupoids.Hom V₀ F₀.toStack) (l : StackInGroupoids.Hom F₀.toStack V₀)
    (hm : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap m).vcomp a₀) (a.vcomp d))
    (hc : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (c.vcomp (F.inclusionOver D).left) ((schemeStackMap s).vcomp a))
    (hc₀ : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (c₀.vcomp (F₀.inclusionOver D₀).left) ((schemeStackMap s₀).vcomp a₀))
    (he : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((e.vcomp (b.vcomp f)).vcomp (F₀.inclusionOver D₀).left)
      ((F.inclusionOver D).left.vcomp d))
    (hn : @Iso _ Pseudofunctor.StrongTrans.homCategory (n.vcomp f) c₀)
    (hl : @Iso _ Pseudofunctor.StrongTrans.homCategory (f.vcomp l)
      (Pseudofunctor.StrongTrans.id V₀.toSchPseudofunctor))
    (π : StackInGroupoids.Hom V W) (π₀ : StackInGroupoids.Hom V₀ Q.X)
    (t : StackInGroupoids.Hom W Q.X)
    (j : StackInGroupoids.Hom (schemeStack U) W)
    (j₀ : StackInGroupoids.Hom (schemeStack U₀) Q.X)
    (hπ : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((c.vcomp e).vcomp π) ((schemeStackMap i.normalConeToBase).vcomp j))
    (an : (map π₀).obj (schemePointObject n) ⟶ schemePointObject j₀)
    (han : an.base = i₀.normalConeToBase)
    (φ : (map t).obj ((map π).obj (schemePointObject (c.vcomp e))) ⟶
      (map π₀).obj ((map b).obj (schemePointObject (c.vcomp e))))
    (hφ : φ.base = 𝟙 i.normalCone) :
    ∃ (ξ : (map b).obj (schemePointObject (c.vcomp e)) ⟶ schemePointObject n)
      (am : (map π).obj (schemePointObject (c.vcomp e)) ⟶ schemePointObject j)
      (ah : (map t).obj (schemePointObject j) ⟶ schemePointObject j₀),
      ξ.base = Scheme.Hom.normalConeToPullback sq ≫ pullback.fst _ _ ∧
      am.base = i.normalConeToBase ∧ ah.base = h ∧
      (φ ≫ (map π₀).map ξ) ≫ an = (map t).map am ≫ ah := by
  have hp := normalConeToPullback_comp_specialFibre sq m hmp s₀ hs₀ s hs
  obtain ⟨ξ, hξ⟩ := exists_specialFibreBundleChartArrow (D := D) (D₀ := D₀)
    F F₀ _ s s₀ m a a₀ d c c₀ e b n f l hp hm hc hc₀ he hn hl
  obtain ⟨am, ham⟩ := exists_schemePointObject_arrow (c.vcomp e) π i.normalConeToBase j ⟨hπ⟩
  let A := (φ ≫ (map π₀).map ξ) ≫ an
  have hA : A.base = i.normalConeToBase ≫ h := by
    have hb : (show i.normalCone ⟶ i₀.normalCone from φ.base ≫ ξ.base) =
        Scheme.Hom.normalConeToPullback sq ≫ pullback.fst _ _ :=
      (congrArg₂ (fun (f : i.normalCone ⟶ i.normalCone) (g : i.normalCone ⟶ i₀.normalCone) =>
        f ≫ g) hφ hξ).trans (Category.id_comp _)
    refine (congrArg₂ (fun (f : i.normalCone ⟶ i₀.normalCone) (g : i₀.normalCone ⟶ U₀) =>
      f ≫ g) hb han).trans ?_
    obtain ⟨p, hp', -⟩ := exists_normalCone_pullback_linearForm sq
    exact (congrArg (· ≫ i₀.normalConeToBase) hp'.symm).trans (Over.w p)
  obtain ⟨ah, hah, hw⟩ := exists_arrow_over_normalCone_base Q hQ hsep i
    ((map t).obj ((map π).obj (schemePointObject (c.vcomp e)))).fiber
    ((map t).obj (schemePointObject j)).fiber (y := schemePointObject j₀)
    ((map t).map am) ham h A hA
  exact ⟨ξ, am, ah, hξ, ham, hah, hw⟩

end HodgeAtoms.Stack
