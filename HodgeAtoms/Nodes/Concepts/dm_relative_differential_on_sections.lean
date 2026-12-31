module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms

universe u

/-- Characterize a morphism on relative differential sheaves by its values on functions,
using the actual pullback of ring sections and the module adjunction. -/
@[blueprint "dm_relative_differential_on_sections"]
def DmRelativeDifferentialOnSections {X Y X' Y' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hX' : IsDeligneMumford X') (hY' : IsDeligneMumford Y')
    (p : StackInGroupoids.Hom Y X) (p' : StackInGroupoids.Hom Y' X')
    (g : StackInGroupoids.Hom Y' Y)
    (d : (dmModulePullback g hY hY').obj
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1 ⟶
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).1) : Prop :=
  let q := inducedEtaleRingedToposMorphism p hX hY
  let q' := inducedEtaleRingedToposMorphism p' hX' hY'
  let r := inducedEtaleRingedToposMorphism g hY hY'
  let Ω := sheafDifferentialPair q.structureMap
  let Ω' := sheafDifferentialPair q'.structureMap
  let t := (dmModulePullbackAdj g hY hY').homEquiv Ω.1 Ω'.1 d
  let J := etaleTopology Y.toSchPseudofunctor
  let K := etaleTopology Y'.toSchPseudofunctor
  let F := (SheafOfModules.toSheaf _ ⋙ sheafCompose K (forget AddCommGrpCat.{u + 1})).obj Ω'.1
  ∀ (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor)
    (a : (r.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (b : (structureSheafCommRing Y.toSchPseudofunctor).obj.obj (op V)),
    evaluateDirectImageSection (F := F) r.geometric a (t.val.app (op V) (Ω.2.d b)) =
      Ω'.2.d (cotangentPulledBackRingSections r.geometric r.structureMap a b)

end HodgeAtoms
