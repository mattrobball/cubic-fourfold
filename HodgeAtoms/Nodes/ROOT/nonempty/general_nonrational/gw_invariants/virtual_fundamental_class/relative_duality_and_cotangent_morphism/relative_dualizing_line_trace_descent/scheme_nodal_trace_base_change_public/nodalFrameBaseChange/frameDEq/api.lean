module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (pullback pullbackComp pullbackCongr pullbackObjUnitIso
  pullbackExteriorPowerComparison)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- Unfolding of `nodalFrameD` to the explicit chain of pullback comparisons and the chosen
projective-space differential twist isomorphism. -/
theorem nodalFrameD_eq
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M))
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    (A : CommRingCat.{u}) (r : Fin c → A)
    (a : Spec A ⟶ Proj (homogeneousSubmodule R M)) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    [Flat k]
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M)
      (-((c + 1 : ℕ) + 1 : ℤ))) ≅ tilde (ModuleCat.of A A))
    (hD : ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj ((pullback i).obj
      (schemeDifferentialPair (projToSpec R M)).1)).IsQuasicoherent) :
    nodalFrameD c b f i hi hr hs rank A r a k sq t hD =
      let n := c + 1
      let P := Proj (homogeneousSubmodule R M)
      let T := Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))
      let Ω : P.Modules := (schemeDifferentialPair (projToSpec R M)).1
      let eΩ : (SheafOfModules.exteriorPower P.sheaf n).obj Ω ≅ T :=
        (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose
      let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
      (pullback k).mapIso
          ((@asIso _ _ _ _ ((pullbackExteriorPowerComparison i n).app Ω) inferInstance).symm ≪≫
            (pullback i).mapIso eΩ) ≪≫
        (pullbackComp k i).app T ≪≫ (pullbackCongr sq.w).app T ≪≫
        ((pullbackComp q a).app T).symm ≪≫
        (pullback q).mapIso (t ≪≫ tildeSelf) ≪≫ pullbackObjUnitIso q := by
  rfl

end HodgeAtoms
