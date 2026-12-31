module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization.FunctorClauses
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import Mathlib.Basic.Complex.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- One side of the AKMW canonical toroidal lift (arXiv:math/9904135v4, section 4.2). Given a
blow-up sequence functor `BR` on reduced equidimensional `ℂ`-schemes, a map `s : W ⟶ Q`, an ideal
`J` on `Q`, a map `f : W^tor ⟶ W` and an open `U^tor` of `W^tor`, the maps
`ρ : Y ⟶ W`, `r : Z ⟶ Y`, `h : Z ⟶ W^tor` form a canonical lift when: `Y` is an integral separated
finite-type `ℂ`-scheme; `ρ` is the composite of `BR` on `W`; `r` is the composite of the canonical
principalization `Hironaka.Sequence.BP` of the triple on `Y` with ideal `J · O_Y` and empty
boundary; `J · O_Z` is invertible; `f ∘ h = ρ ∘ r`; `r` is proper and `h` is a modification (proper
and birational); `Y` and `Z` are smooth; `h⁻¹(U^tor) ⊆ Z` is a toroidal embedding and `h` a toroidal
morphism; if `W` is complete then so are `Y` and `Z`; and `ρ` is an isomorphism over every open
of `W` that is smooth over `ℂ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.lift_side"]
def IsCanonicalToroidalLiftSide
    (BR : BlowUpSequenceFunctor (ReducedEquidimensionalScheme ℂ))
    {W Wtor Y Z : Over 𝐒} {Q : Scheme}
    [IsIntegral Wtor.left] [IsSeparated Wtor.hom]
    [LocallyOfFiniteType Wtor.hom] [QuasiCompact Wtor.hom]
    [IsIntegral Z.left] [IsSeparated Z.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    (s : W.left ⟶ Q) (J : Q.IdealSheafData) (f : Wtor.left ⟶ W.left)
    (Utor : Wtor.left.Opens) (rho : Y ⟶ W) (r : Z ⟶ Y) (h : Z ⟶ Wtor) : Prop :=
  IsIntegral Y.left ∧ IsSeparated Y.hom ∧ LocallyOfFiniteType Y.hom ∧ QuasiCompact Y.hom ∧
  ∃ (X : ReducedEquidimensionalScheme ℂ) (T : Triple ℂ)
    (hX : X.obj.left = W.left) (hY : Y.left = (BR X).last)
    (hTX : T.X.left = Y.left)
    (_hTI : T.I = ((J.comap s).comap rho.left).comap (eqToHom hTX))
    (hZ : Z.left = (Hironaka.Sequence.BP T).last),
    X.obj.hom = eqToHom hX ≫ W.hom ∧
    T.X.hom = eqToHom hTX ≫ Y.hom ∧
    IsEmpty T.E.ι ∧
    T.IsPrincipalizedBy (Hironaka.Sequence.BP T) ∧
    rho.left = eqToHom hY ≫ ((BR X).composite ≫ eqToHom hX) ∧
    r.left = eqToHom hZ ≫ ((Hironaka.Sequence.BP T).composite ≫ eqToHom hTX) ∧
    ((J.comap s).comap (r.left ≫ rho.left)).IsInvertible ∧
    h.left ≫ f = r.left ≫ rho.left ∧
    IsProper r.left ∧
    TauCeti.AlgebraicGeometry.IsModification h.left ∧
    Smooth Y.hom ∧ Smooth Z.hom ∧
    IsToroidalEmbedding Z (h.left ⁻¹ᵁ Utor) ∧
    IsToroidalMorphism (h.left ⁻¹ᵁ Utor) Utor h ∧
    (IsProper W.hom → IsProper Y.hom ∧ IsProper Z.hom) ∧
    ∀ U : W.left.Opens, Smooth (U.ι ≫ W.hom) → IsIso (rho.left ∣_ U)

end HodgeAtoms
