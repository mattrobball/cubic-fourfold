module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.KrullDimension
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.points.basic
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.space_scheme.points_irreducible
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api.of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.space_scheme.rel_dim_le_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.space_scheme.representable_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.space_scheme.proper_yoneda
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dimension
import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Reduced

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A proper algebraic space over the spectrum of a field whose point space is irreducible
and which has an étale atlas by a reduced scheme of dimension one is represented by an
integral scheme of dimension one, proper over the field: irreducibility of the representing
scheme comes from irreducibility of the point space, not from integrality of the atlas
scheme. This is Stacks Project Tag 0ADD in the dimension-one case. -/
@[blueprint "contracted_image.normalization_generic_fibre_scheme.space_scheme"]
theorem normalizationGenericFibre_space_scheme (L : CommRingCat.{u}) (hL : IsField L)
    (P : SchemePresheaf.{u}) (hP : IsAlgebraicSpace P)
    (q : P ⟶ yoneda.obj (Spec L)) (hq : IsProperHom q)
    (hPirr : IrreducibleSpace (Points P))
    (U : Scheme.{u}) [AlgebraicGeometry.IsReduced U]
    (p : yoneda.obj U ⟶ P) (hp : Spaces.EtaleAtlas p)
    (hUdim : topologicalKrullDim U = 1) :
    ∃ (F : Scheme.{u}) (e : yoneda.obj F ≅ P),
      AlgebraicGeometry.IsIntegral F ∧ topologicalKrullDim F = 1 ∧
        IsProper (yoneda.preimage (e.hom ≫ q)) := by
  obtain ⟨κ, hκ, hsl, hcof, hsize⟩ :=
    Stacks.AlgebraicGeometry.exists_size_cutoff ({U, Spec L} : Set Scheme.{u})
  let B : Stacks.AlgebraicGeometry.BigFppfSite.{u} :=
    Stacks.AlgebraicGeometry.BigFppfSite.ofCutoff κ hκ hsl hcof ({U, Spec L} : Set Scheme.{u}) hsize
  have hU : B.Contains U := hsize U (by simp)
  have hS : B.Contains (Spec L) := hsize _ (by simp)
  have hrel := @normalizationGenericFibre_space_scheme_rel_dim_le_one
    L hL.toField P hP q hq U p hp hUdim B hS hU
  obtain ⟨F, r, e, he⟩ := normalizationGenericFibre_space_scheme_representable_exists
    L hL P hP q hq U p hp hUdim B hS hU hrel
  have ha : EtaleAtlas (p ≫ e.inv) := hp.comp_iso e.symm
  let f : U ⟶ F := yoneda.preimage (p ≫ e.inv)
  have hfmap : yoneda.map f = p ≫ e.inv := yoneda.map_preimage _
  have hf : Etale f ∧ Surjective f :=
    (etaleAtlas_yoneda_map_iff f).mp (by rw [hfmap]; exact ha)
  letI : Etale f := hf.1
  letI : Surjective f := hf.2
  haveI : AlgebraicGeometry.IsReduced F := Stacks.AlgebraicGeometry.isReduced_of_flat_of_surjective f
  haveI : IrreducibleSpace F :=
    normalizationGenericFibre_space_scheme_points_irreducible F P e hPirr
  have hdimF : topologicalKrullDim F = 1 :=
    (Scheme.Hom.topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite f).symm.trans
      hUdim
  have hproperHom : IsProperHom (e.hom ≫ q) :=
    (isProperHom_iff_of_iso e rfl).mpr hq
  have hpre : yoneda.preimage (e.hom ≫ q) = r := by
    rw [he]
    exact yoneda.preimage_map r
  refine ⟨F, e, isIntegral_of_irreducibleSpace_of_isReduced F, hdimF, ?_⟩
  rw [hpre]
  exact normalizationGenericFibre_space_scheme_proper_yoneda r (by rw [← he]; exact hproperHom)

end HodgeAtoms.Stack
