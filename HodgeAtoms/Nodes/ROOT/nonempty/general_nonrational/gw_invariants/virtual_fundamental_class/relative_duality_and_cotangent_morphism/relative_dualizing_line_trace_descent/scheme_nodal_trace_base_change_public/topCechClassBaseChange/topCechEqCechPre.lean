module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.CategoryTheory
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
open SymmetricAlgebra (ι)
open Opposite TopologicalSpace
open CategoryTheory.Limits

namespace HodgeAtoms

universe u

local notation "pc[" x "]" =>
  (@Ideal.primeCompl _ _ (HomogeneousIdeal.toIdeal (ProjectiveSpectrum.asHomogeneousIdeal x))
    (ProjectiveSpectrum.isPrime x))

/-- The ordered top Čech class of projective space, stated for an arbitrary cover equivalent to the
standard one: the standard-cover identification, transported along the equality of covers. -/
theorem projectiveSpaceTopCechClass_eq_cech_pre {R M R' M' : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] [CommRing R'] [AddCommGroup M'] [Module R' M'] (n : ℕ)
    (_b : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    (b' : Module.Basis (ULift.{u} (Fin (n + 1))) R' M')
    (V : ULift.{u} (Fin (n + 1)) → (Proj (homogeneousSubmodule R' M')).Opens)
    (hV : V = fun i => Proj.basicOpen (homogeneousSubmodule R' M')
      (SymmetricAlgebra.ι R' M' (b' i))) :
    let A := homogeneousSubmodule R' M'

    let F := Proj.twistingSheaf A (-(n + 1 : ℤ))
    let P := ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj F).obj
    let K := (strictMonoCechComplexFunctor V).obj P
    ∃ (hAffine : ∀ s : Finset (ULift.{u} (Fin (n + 1))), s.Nonempty → IsAffineOpen (s.inf V))
      (hcover : ⨆ i, V i = ⊤)
      (z : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ K.X n) (hz : z ≫ K.d n (n + 1) = 0),
      (∀ a : {a : Fin (n + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a},
        ∀ x : (∏ᶜ fun j ↦ V (a.val j) : (Proj A).Opens),
        ∀ hx : (∏ i, SymmetricAlgebra.ι R' M' (b' i)) ∈ pc[x.1],
        (((strictMonoCechComplexπ V P a) (z (ULift.up 1))).val x : Localization pc[x.1]) =
          Localization.mk 1 (⟨_, hx⟩ : pc[x.1])) ∧
      projectiveSpaceTopCechClass n b' =
        (AlgebraicGeometry.Scheme.Modules.homologyCechComplexIsoCohomology V hAffine hcover F n).hom
          (HomologicalComplex.homologyMap (strictMonoCechComplexHomotopyEquiv V P).inv n
            ((K.liftCycles' z (n + 1) (by simp) hz ≫ K.homologyπ n) (ULift.up (1 : ℤ)))) := by
  subst hV
  exact projectiveSpaceTopCechClass_eq_cech_public n b'

end HodgeAtoms
