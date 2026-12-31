module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.atlas_base_change
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- An affine étale chart of a finite type DM stack over an affine base gives
a separated finite type DM stack over that base. -/
theorem regularSpecialization_chartDM {S U : Scheme.{0}} [IsAffine S] [IsAffine U]
    {X : StackOver S} (hX : IsSeparatedDMFiniteType X)
    (a : StackInGroupoids.Hom (schemeStack U) X.X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a) :
    IsSeparatedDMFiniteType (⟨schemeStack U, a.vcomp X.toBase⟩ : StackOver S) := by
  have hs : IsRepresentableWith (HoldsViaSome @Smooth) a := by
    refine ⟨ha.1, ha.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := ha.2.2 T t
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  obtain ⟨hAlg, A, _, hft⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff X).mp hX.2.2
  have h := chartStr_locallyOfFiniteType X
    ((dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff X).mpr ⟨hAlg, A, hft⟩) a hs
  let g := homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj S) (a.vcomp X.toBase)
  have e : yoneda.preimage g = g.app (op U) (𝟙 U) := by
    have t := congrArg (fun f : yoneda.obj U ⟶ yoneda.obj S => f.app (op U) (𝟙 U))
      (yoneda.map_preimage g)
    change 𝟙 U ≫ yoneda.preimage g = _ at t
    exact (Category.id_comp _).symm.trans t
  have hfin : LocallyOfFiniteType (yoneda.preimage g) := by rw [e]; exact h
  rw [delta_flat_strongTrans_eq_schemeStackMap (a.vcomp X.toBase)]
  exact @schemeStackOver_dm_ft S (Over.mk (yoneda.preimage g))
    (inferInstanceAs (IsSeparated (yoneda.preimage g))) hfin
    (inferInstanceAs (QuasiCompact (yoneda.preimage g)))

end HodgeAtoms.Stack
