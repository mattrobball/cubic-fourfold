module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.cone_chart
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.atlas_cover
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.chart_data
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.etale_covers
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- The base of an arrow on parameter-preserving charts lies over the relative affine line. -/
theorem coneSpecialization_towerParameter {S T T' D D' : Scheme.{u}}
    {Y Y' : StackInGroupoids.{u}} (p : StackInGroupoids.Hom Y (schemeStack (𝔸(PUnit.{u+1}; S))))
    (p' : StackInGroupoids.Hom Y' (schemeStack (𝔸(PUnit.{u+1}; S))))
    (m : StackInGroupoids.Hom Y' Y) (hm : m.vcomp p = p')
    {d : StackInGroupoids.Hom (schemeStack D) Y} {d' : StackInGroupoids.Hom (schemeStack D') Y'}
    {π : D ⟶ 𝔸(PUnit.{u+1}; T)} {π' : D' ⟶ 𝔸(PUnit.{u+1}; T')}
    {t : T ⟶ S} {t' : T' ⟶ S}
    (hd : d.vcomp p = schemeStackMap (π ≫ AffineSpace.map PUnit.{u+1} t))
    (hd' : d'.vcomp p' = schemeStackMap (π' ≫ AffineSpace.map PUnit.{u+1} t'))
    (r : T' ⟶ T) (f : (map m).obj (schemePointObject d') ⟶ schemePointObject d)
    (hf : f.base ≫ π ≫ (𝔸(PUnit.{u+1}; T) ↘ T) = (π' ≫ (𝔸(PUnit.{u+1}; T') ↘ T')) ≫ r) :
    f.base ≫ π = π' ≫ AffineSpace.map PUnit.{u+1} r := by
  obtain ⟨pt, hp, hpt, -⟩ := exists_parameter_points p
  have he : (d'.vcomp m).vcomp p = schemeStackMap (π' ≫ AffineSpace.map PUnit.{u+1} t') :=
    (strongTrans_vcomp_assoc d' m p).trans ((congrArg d'.vcomp hm).trans hd')
  have h : f.base ≫ π ≫ AffineSpace.map PUnit.{u+1} t = π' ≫ AffineSpace.map PUnit.{u+1} t' :=
    (congrArg (f.base ≫ ·) (hpt d _ hd).symm).trans ((hp f).trans (hpt (d'.vcomp m) _ he))
  refine AffineSpace.hom_ext ?_ fun i => ?_
  · simpa only [Category.assoc, AffineSpace.map_over] using hf
  · have hi := congrArg (fun k => k.appTop (AffineSpace.coord S i)) h
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord] at hi ⊢
    exact hi

/-- Sections on a stack which agree on a terminal chart over an étale atlas agree everywhere. -/
theorem coneSpecialization_sectionExt {S : Scheme.{u}} {W : StackOver S} {C : StackInGroupoids.{u}}
    (ζ : StackInGroupoids.Hom C W.X) (E : StackFiniteLocallyFreeModule W.X)
    (s t : ((map ζ).op ⋙ E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).sections)
    {x : W.X.toSchPseudofunctor.CoGrothendieck} (j : StackInGroupoids.Hom (schemeStack x.base) W.X)
    (hj : (j.app ⟨op x.base⟩).toFunctor.obj ⟨⟨𝟙 x.base⟩⟩ = x.fiber)
    (he : IsRepresentableWith (HoldsViaSome @Etale) j)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) j)
    {y : C.toSchPseudofunctor.CoGrothendieck} (n : (map ζ).obj y ⟶ x)
    (hn : Nonempty (IsTerminal (CostructuredArrow.mk n)))
    (h : s.1 (op y) = t.1 (op y)) : ∀ z, s.1 (op z) = t.1 (op z) := by
  have hx : schemePointObject j = x := by
    exact congrArg (fun a => Pseudofunctor.CoGrothendieck.mk x.base a) hj
  intro z
  obtain ⟨x', e, he', hs', ⟨k⟩⟩ := exists_etale_cover_to_atlas j he hs ((map ζ).obj z)
  obtain ⟨z', f, g, hfe, hfs, -⟩ := exists_arrow_over_image ζ (𝟙 W.X.toSchPseudofunctor) z e
  obtain ⟨a, -, -⟩ := (terminal_arrow_iff n).1 hn z' (g ≫ k ≫ eqToHom hx)
  refine bundle_section_ext_of_etale_surjective ζ E f (hfe he') (hfs hs') _ _ ?_
  have h' : s.1 (op z') = t.1 (op z') := by
    rw [← s.2 a.op, ← t.2 a.op]
    exact congrArg _ h
  exact (s.2 f.op).trans (h'.trans (t.2 f.op).symm)
end HodgeAtoms.Stack
