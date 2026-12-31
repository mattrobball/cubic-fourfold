module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_cover
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_omega_comparison
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_chart_transport
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack

set_option backward.isDefEq.respectTransparency false

theorem qrrCover_omegaTransport {U M : StackInGroupoids.{0}} {D C T : Scheme.{0}}
    {f : StackInGroupoids.Hom U M}
    {t : StackInGroupoids.Hom (schemeStack T) M} {p : D ⟶ T} {r : C ⟶ T}
    {a : StackInGroupoids.Hom (schemeStack D) U} {b : StackInGroupoids.Hom (schemeStack C) U}
    (sq : IsTwoCartesian a (schemeStackMap p) f t)
    (sq' : IsTwoCartesian b (schemeStackMap r) f t)
    [PrestableFamily p] [PrestableFamily r] (E : StackFiniteLocallyFreeModule U)
    (h : Nonempty ((E.pullback (schemePointObject b)).obj ≅
      schemeNodalDualizingLine (𝟙 T) r r (Category.comp_id _))) :
    Nonempty ((E.pullback (schemePointObject a)).obj ≅
      schemeNodalDualizingLine (𝟙 T) p p (Category.comp_id _)) := by
  obtain ⟨i,hi,⟨he⟩⟩ := qrrCover_chartTransport sq sq'
  obtain ⟨m,hm⟩ := exists_schemeStack_arrow i.hom (𝟙 C) i.hom (Category.comp_id _)
  let k : schemePointObject a ⟶ schemePointObject b :=
    (Pseudofunctor.CoGrothendieck.ι U.toSchPseudofunctor D).map he.hom ≫
      (Pseudofunctor.CoGrothendieck.map b).map m
  have hk : k.base = i.hom := (Category.id_comp m.base).trans hm
  have t₁ : (E.pullback (schemePointObject a)).obj ≅
      (Scheme.Modules.pullback i.hom).obj (E.pullback (schemePointObject b)).obj :=
    (ObjectProperty.ι _).mapIso (stackFiniteLocallyFree_trans E k).symm ≪≫
      eqToIso ((FiniteLocallyFreeSheaf.pullback_obj_obj k.base _).trans
        (congrArg (fun u : D ⟶ C => (Scheme.Modules.pullback u).obj
          (E.pullback (schemePointObject b)).obj) hk))
  have pb : IsPullback i.hom p r (𝟙 T) :=
    IsPullback.of_horiz_isIso ⟨hi.trans (Category.comp_id _).symm⟩
  exact ⟨t₁ ≪≫ (Scheme.Modules.pullback i.hom).mapIso h.some ≪≫
    schemeNodalDualizingLineBaseChangeIso (inferInstanceAs (PrestableFamily r)) pb⟩

end HodgeAtoms
