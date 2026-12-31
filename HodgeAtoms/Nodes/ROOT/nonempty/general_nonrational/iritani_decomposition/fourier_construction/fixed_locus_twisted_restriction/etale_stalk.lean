module
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.RingHom.Unramified
public import Mathlib.RingTheory.RingHom.Flat
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import Hironaka.Scheme.IdealSheaf.Derivative.Pullback

public section
open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms

/-- The affine coordinates of an étale chart restrict to a flat and
formally étale map to the local ring, with its local spectrum triangle. -/
theorem bigJFixed_etale_stalk {A : CommRingCat.{0}} {W : Scheme.{0}}
    (ψ : W ⟶ Spec A) [Etale ψ] (w : W) :
    ∃ f : A ⟶ W.presheaf.stalk w, Spec.map f = W.fromSpecStalk w ≫ ψ ∧
      f.hom.FormallyEtale ∧ f.hom.Flat := by
  let x := ψ w
  have : x.asIdeal.IsPrime := x.isPrime
  let m : A ⟶ (Spec A).presheaf.stalk x := StructureSheaf.toStalk A x
  let := m.hom.toAlgebra
  have : IsLocalization.AtPrime ((Spec A).presheaf.stalk x) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (R := (A : Type)) x
  let n := ψ.stalkMap w
  refine ⟨m ≫ n,?_,?_,?_⟩
  · rw [Spec.map_comp,← Scheme.SpecMap_stalkMap_fromSpecStalk ψ,Spec.fromSpecStalk_eq']
    rfl
  · have hm : m.hom.FormallyEtale := by
      exact Algebra.FormallyEtale.of_isLocalization x.asIdeal.primeCompl
    have hn : n.hom.FormallyEtale := by
      let := n.hom.toAlgebra
      have : Algebra.FormallySmooth ((Spec A).presheaf.stalk x) (W.presheaf.stalk w) :=
        Scheme.Hom.formallySmooth_stalkMap ψ w
      have : Algebra.FormallyUnramified ((Spec A).presheaf.stalk x) (W.presheaf.stalk w) :=
        FormallyUnramified.stalkMap ψ w
      exact Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth
    exact hm.comp hn
  · have hm : m.hom.Flat := by
      exact IsLocalization.flat ((Spec A).presheaf.stalk x) x.asIdeal.primeCompl
    exact hm.comp (Flat.stalkMap ψ w)

end HodgeAtoms
