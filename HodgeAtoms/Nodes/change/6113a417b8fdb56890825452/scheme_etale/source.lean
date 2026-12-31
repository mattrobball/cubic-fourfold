module

public meta import HodgeAtoms.Blueprint.Attr
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_quasicoherent
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_etale.source_map
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_etale.source_map_bijective
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- Pulling back relative differentials along an étale morphism over a fixed base
gives the relative differentials of the new source, compatibly with the derivations. -/
@[blueprint "stack_relative_differential_scheme_etale_source"]
theorem schemeDifferentialPair_etaleSource {V W V' : Scheme.{u}}
    (p : V ⟶ W) (i : V' ⟶ V) [Etale i] :
    ∃ e : (Scheme.Modules.pullback i).obj (schemeDifferentialPair p).1 ≅
        (schemeDifferentialPair (i ≫ p)).1,
      ∀ (U : V.Opens) (a : V.sheaf.obj.obj (op U)),
        (((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ e.hom).app U)
            ((schemeDifferentialPair p).2.d a) =
          (schemeDifferentialPair (i ≫ p)).2.d (i.c.app (op U) a) := by
  obtain ⟨m, hm⟩ := schemeDifferentialPair_etaleSourceMap_exists p i
  letI : (show V.Modules from (schemeDifferentialPair p).1).IsQuasicoherent :=
    schemeDifferentialPair_isQuasicoherent p
  letI : (show V'.Modules from
      (Scheme.Modules.pullback i).obj (schemeDifferentialPair p).1).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pullback i (schemeDifferentialPair p).1
  letI : (show V'.Modules from (schemeDifferentialPair (i ≫ p)).1).IsQuasicoherent :=
    schemeDifferentialPair_isQuasicoherent (i ≫ p)
  letI : IsIso m := by
    apply Scheme.Modules.Hom.isIso_of_bijective_app (φ := m)
      (U := fun U : V'.affineOpens => U.val)
    · intro U
      exact U.property
    · exact iSup_affineOpens_eq_top V'
    · intro U
      exact schemeDifferentialPair_etaleSourceMap_bijectiveOnAffine p i m hm U
  refine ⟨asIso m, ?_⟩
  intro U a
  exact hm U a

end HodgeAtoms
