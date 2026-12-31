module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

/-- Perfect amplitude in degrees `[-1, 0]` is invariant under isomorphism in the derived
category. -/
theorem perfectAmplitudeComplex_of_iso {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing X.toSchPseudofunctor)))]
    {E E' : DerivedCategory (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))}
    (i : E ≅ E') (h : PerfectAmplitudeComplex X hX E) : PerfectAmplitudeComplex X hX E' := by
  obtain ⟨ι, V, v, hetale, hjoint, hlocal⟩ := h
  refine ⟨ι, V, v, hetale, hjoint, fun j => ?_⟩
  obtain ⟨hVj, inst, P, hzero, hfree, ⟨k⟩⟩ := hlocal j
  exact ⟨hVj, inst, P, hzero, hfree,
    ⟨(dmStackDerivedPullback (v j) hX hVj).mapIso i.symm ≪≫ k⟩⟩

end HodgeAtoms
