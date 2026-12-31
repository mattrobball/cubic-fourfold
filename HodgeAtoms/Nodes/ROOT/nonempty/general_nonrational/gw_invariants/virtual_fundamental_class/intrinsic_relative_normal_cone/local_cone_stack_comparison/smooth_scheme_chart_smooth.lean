module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_map_smooth_of_is_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas

@[expose] public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "SmallRing" P:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
set_option backward.isDefEq.respectTransparency false in
/-- The chart map of a compatible presentation of a smooth scheme morphism is smooth. -/
@[blueprint "smooth_scheme_chart_smooth"]
theorem smoothSchemeChartSmooth
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    {P : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack P) S)
    (hP : IsDeligneMumford (schemeStack P))
    (_ : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hp : IsRepresentableWith (fun _ _ _ => True) p)
    (a : SmoothAtlas S.toSchPseudofunctor) :
    Smooth (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).chartMap := by
  have hSmooth : IsRepresentableWith (HoldsViaSome @Smooth) p := by assumption
  obtain ⟨r, ex, es, -, hr_etale, -⟩ :=
    (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).etaleCover
  have hSnd : IsRepresentableWith (HoldsViaSome @Smooth)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p
        (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).base.map) :=
    twoFibreProductSnd_isRepresentableWith p
      (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).base.map
      (P := HoldsViaSome @Smooth) hSmooth
  have hcomp : IsRepresentableWith (HoldsViaSome @Smooth)
      (r.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p
        (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).base.map)) :=
    compositionRepresentableEtaleSmooth r
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p
        (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).base.map) hr_etale hSnd
  have hScheme : IsRepresentableWith (HoldsViaSome @Smooth)
      (HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map
          (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).chartMap)) :=
    isRepresentableWith_of_iso es hcomp
  exact schemeMap_smooth_of_isRepresentableSmooth
    (RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).chartMap hScheme

end HodgeAtoms.Stack
