module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.pullback_iso
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.pullback_square
import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_etale.source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.scheme_differential_pair_relative_differentials_spec_iso

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective

universe u

namespace HodgeAtoms

variable (R : Type u) [CommRing R]

/-- An étale morphism over an affine base pulls the tangent determinant back to the tangent
determinant. -/
theorem tangentDeterminant_pullback_etale {X Y : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of R))] [Y.Over (Spec (CommRingCat.of R))] (e : X ⟶ Y)
    [AlgebraicGeometry.Etale e]
    (he : e ≫ (Y ↘ Spec (CommRingCat.of R)) = X ↘ Spec (CommRingCat.of R)) (n : ℕ)
    [SmoothOfRelativeDimension n (X ↘ Spec (CommRingCat.of R))]
    [SmoothOfRelativeDimension n (Y ↘ Spec (CommRingCat.of R))] :
    Nonempty (tangentDeterminant (R := R) (X := X) n ≅
      (InvertibleSheaf.pullback e).obj (tangentDeterminant (R := R) (X := Y) n)) := by
  haveI : Smooth (X ↘ Spec (CommRingCat.of R)) := SmoothOfRelativeDimension.smooth n _
  haveI : Smooth (Y ↘ Spec (CommRingCat.of R)) := SmoothOfRelativeDimension.smooth n _
  -- Isomorphism between the relative differentials of `X` and the pulled back ones of `Y`.
  let eY : (HodgeAtoms.schemeDifferentialPair (Y ↘ Spec (CommRingCat.of R))).1 ≅
      Y.relativeDifferentials R :=
    Classical.choice (HodgeAtoms.Stack.schemeDifferentialPair_relativeDifferentials_specIso
      (R := R) (Y := Y))
  let eX : (HodgeAtoms.schemeDifferentialPair (X ↘ Spec (CommRingCat.of R))).1 ≅
      X.relativeDifferentials R :=
    Classical.choice (HodgeAtoms.Stack.schemeDifferentialPair_relativeDifferentials_specIso
      (R := R) (Y := X))
  obtain ⟨ePair, -⟩ := HodgeAtoms.schemeDifferentialPair_etaleSource
    (p := Y ↘ Spec (CommRingCat.of R)) e
  let ePair' : (Scheme.Modules.pullback e).obj
        (HodgeAtoms.schemeDifferentialPair (Y ↘ Spec (CommRingCat.of R))).1 ≅
      (HodgeAtoms.schemeDifferentialPair (X ↘ Spec (CommRingCat.of R))).1 :=
    ePair ≪≫ eqToIso (congrArg
      (fun h : X ⟶ Spec (CommRingCat.of R) => (HodgeAtoms.schemeDifferentialPair h).1) he)
  let cMod : X.relativeDifferentials R ≅
      (Scheme.Modules.pullback e).obj (Y.relativeDifferentials R) :=
    eX.symm ≪≫ ePair'.symm ≪≫ (Scheme.Modules.pullback e).mapIso eY
  let c : (FiniteLocallyFreeSheaf.relativeDifferentials R X).obj ≅
      ((FiniteLocallyFreeSheaf.pullback e).obj
        (FiniteLocallyFreeSheaf.relativeDifferentials R Y)).obj :=
    eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj R X) ≪≫
      cMod ≪≫
      eqToIso ((FiniteLocallyFreeSheaf.pullback_obj_obj e _).trans
        (congrArg (Scheme.Modules.pullback e).obj
          (FiniteLocallyFreeSheaf.relativeDifferentials_obj R Y))).symm
  obtain ⟨TX, hTX, hX⟩ := exists_tangentDeterminant_eq R X n
  obtain ⟨TY, hTY, hY⟩ := exists_tangentDeterminant_eq R Y n
  rw [hX, hY]
  let cd : (FiniteLocallyFreeSheaf.relativeDifferentials R X).dual ≅
      ((FiniteLocallyFreeSheaf.pullback e).obj
        (FiniteLocallyFreeSheaf.relativeDifferentials R Y)).dual :=
    ObjectProperty.isoMk _ (SheafOfModules.dualIso (R := X.sheaf) c)
  let t : TX ≅ (FiniteLocallyFreeSheaf.FixedRank.pullback e).obj TY :=
    ObjectProperty.isoMk _ (eqToIso hTX ≪≫ cd ≪≫
      (FiniteLocallyFreeSheaf.pullbackDualIso e _).symm ≪≫
      eqToIso ((FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj e TY).trans
        (congrArg (FiniteLocallyFreeSheaf.pullback e).obj hTY)).symm)
  exact ⟨(FiniteLocallyFreeSheaf.determinant X n).mapIso t ≪≫
    ((FiniteLocallyFreeSheaf.pullbackDeterminantIso e n).app TY).symm⟩

end HodgeAtoms
