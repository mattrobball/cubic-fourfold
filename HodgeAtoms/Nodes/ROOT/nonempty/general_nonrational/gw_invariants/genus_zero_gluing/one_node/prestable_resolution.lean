module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.prestable_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.comparison_relative_map_obstruction_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.universal_lift_equivalence_between_squares

public section
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

/-- The two resolutions compute the same relative obstruction complex. -/
theorem PrestableTheory.resolution_iso {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (T T' : PrestableTheory Y n β) :
    Nonempty (@Iso (DerivedCategory.{1} (DifferentialStackModules (stableMapDMRealization Y n β).X))
      inferInstance (DerivedCategory.Q.obj T.theory.pot.resolution)
      (DerivedCategory.Q.obj T'.theory.pot.resolution)) := by
  -- The two universal curves are equivalent over the stable-map stack, carrying target maps.
  obtain ⟨θ, hθ, hcellπ, hcellF⟩ := universal_lift_self_equivalence_between_squares
    Y n β T.p T.q T'.p T'.q T.theory.h T'.theory.h T.theory.F T'.theory.F
    T.theory.valid.1 T'.theory.valid.1
  let Ω := (sheafDifferentialPair
    (inducedEtaleRingedToposMorphism (schemeStackMap Y.structureMap)
      (SDM (Spec (.of ℂ))) (SDM Y.scheme)).structureMap).1
  obtain ⟨mid⟩ := nonempty_iso_relativeMapObstructionComplex_of_lift
    T.theory.F T'.theory.F
    (TauCeti.Stack.twoFiberProduct.fst T.p T.q)
    (TauCeti.Stack.twoFiberProduct.fst T'.p T'.q)
    (SDM Y.scheme) T.theory.hU T'.theory.hU T.theory.hM Ω θ hθ hcellπ
    hcellF.some.symm
  -- Each resolution is the direct image computing the relative complex, at its own atlases.
  have left := (stableMapObstructionComplexWith_iff Y.structureMap T.p T.q
    (TauCeti.Stack.twoFiberProduct.fst T.p T.q)
    (TauCeti.Stack.twoFiberProduct.snd T.p T.q)
    (twoFibreProductComm T.p T.q) T.theory.hM T.theory.hU T.theory.hB T.theory.hC
    T.theory.hρ T.theory.h T.theory.F _ _ _ _ _).mp
    T.theory.valid.2.2.2.2.2
  have right := (stableMapObstructionComplexWith_iff Y.structureMap T'.p T'.q
    (TauCeti.Stack.twoFiberProduct.fst T'.p T'.q)
    (TauCeti.Stack.twoFiberProduct.snd T'.p T'.q)
    (twoFibreProductComm T'.p T'.q) T'.theory.hM T'.theory.hU T'.theory.hB T'.theory.hC
    T'.theory.hρ T'.theory.h T'.theory.F _ _ _ _ _).mp
    T'.theory.valid.2.2.2.2.2
  obtain ⟨i⟩ := left.2.1
  obtain ⟨j⟩ := right.2.1
  refine Exists.elim left.2.2.2 fun _ h => Exists.elim h fun _ h =>
    Exists.elim h fun _ h => Exists.elim h fun eE _ => ?_
  refine Exists.elim right.2.2.2 fun _ h => Exists.elim h fun _ h =>
    Exists.elim h fun _ h => Exists.elim h fun eE' _ => ?_
  exact ⟨eE ≪≫ i ≪≫ mid ≪≫ j.symm ≪≫ eE'.symm⟩

end HodgeAtoms.Stack
