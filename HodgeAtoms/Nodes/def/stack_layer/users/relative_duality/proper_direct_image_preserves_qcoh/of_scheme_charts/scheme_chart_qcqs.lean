module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api.of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.space_scheme.proper_yoneda

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The scheme chart of a proper morphism of stacks is quasi-compact and
quasi-separated: if `f` is proper, `t : h_T ⟶ S`, `R` represents `X ×_S h_T`
and `e : R.space ≅ h_U`, then the scheme morphism
`g := yoneda.preimage (e.inv ≫ R.toBase) : U ⟶ T` is quasi-compact and
quasi-separated. -/
theorem properSchemeChart_quasiCompact_and_quasiSeparated
    {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G} (hf : IsProperStack f)
    {T U : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep f t) (e : R.space ≅ yoneda.obj U) :
    QuasiCompact (yoneda.preimage (e.inv ≫ R.toBase)) ∧
      QuasiSeparated (yoneda.preimage (e.inv ≫ R.toBase)) := by
  obtain ⟨R₀, hR₀⟩ := ((isRepresentableWith_iff f).mp hf).2.2 T t
  obtain ⟨e₀, he₀⟩ := space_representation_iso_over_base R₀ R
  set g : U ⟶ T := yoneda.preimage (e.inv ≫ R.toBase) with hg
  have hmap : yoneda.map g = e.inv ≫ R.toBase := yoneda.map_preimage _
  have hmid : e.hom ≫ (e.inv ≫ R.toBase) = R.toBase := by
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have hover : (e₀ ≪≫ e).hom ≫ yoneda.map g = R₀.toBase := by
    rw [Iso.trans_hom, hmap, Category.assoc e₀.hom e.hom (e.inv ≫ R.toBase), hmid, he₀]
  have hproper : IsProperHom (yoneda.map g) :=
    (isProperHom_iff_of_iso (e₀ ≪≫ e) hover).mp hR₀
  have hgproper : IsProper g :=
    normalizationGenericFibre_space_scheme_proper_yoneda g hproper
  haveI : IsProper g := hgproper
  exact ⟨inferInstanceAs (QuasiCompact g), inferInstanceAs (QuasiSeparated g)⟩

end HodgeAtoms.Stack

