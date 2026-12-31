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


/-- Both projections of an étale refinement induce maps over the same
localized base, even when the two images of the point are identified
only by an equality. -/
theorem bigJFixed_stalk_comparison {R L : Type} [CommRing R] [CommRing L] [Algebra R L]
    (M : Submonoid R) [IsLocalization M L] {P W : Scheme.{0}}
    (π : W ⟶ Spec (.of R)) (f : P ⟶ W) [Etale f]
    (z : P) (w : W) (fw : f z = w)
    [Algebra L (W.presheaf.stalk w)] [Algebra L (P.presheaf.stalk z)]
    (hw : Spec.algebraMap L (W.presheaf.stalk w) ≫ Spec.algebraMap R L =
      W.fromSpecStalk w ≫ π)
    (hz : Spec.algebraMap L (P.presheaf.stalk z) ≫ Spec.algebraMap R L =
      P.fromSpecStalk z ≫ f ≫ π) :
    ∃ g : W.presheaf.stalk w →ₐ[L] P.presheaf.stalk z, g.toRingHom.FormallyEtale ∧
      g.toRingHom.Flat ∧ Spec.map (CommRingCat.ofHom g.toRingHom) ≫ W.fromSpecStalk w =
        P.fromSpecStalk z ≫ f := by
  subst w
  let m := f.stalkMap z
  have comm : m.hom.comp (algebraMap L (W.presheaf.stalk (f z))) =
      algebraMap L (P.presheaf.stalk z) := by
    apply IsLocalization.ringHom_ext M
    have he : CommRingCat.ofHom (algebraMap R L) ≫
        CommRingCat.ofHom (algebraMap L (W.presheaf.stalk (f z))) ≫ m =
        CommRingCat.ofHom (algebraMap R L) ≫ CommRingCat.ofHom (algebraMap L (P.presheaf.stalk z)) := by
      apply Spec.map_injective
      rw [Spec.map_comp,Spec.map_comp,Spec.map_comp,Category.assoc]
      change Spec.map m ≫ Spec.algebraMap L (W.presheaf.stalk (f z)) ≫ Spec.algebraMap R L =
        Spec.algebraMap L (P.presheaf.stalk z) ≫ Spec.algebraMap R L
      rw [hw,hz,← Category.assoc,Scheme.SpecMap_stalkMap_fromSpecStalk f,Category.assoc]
    exact congrArg CommRingCat.Hom.hom he
  let g : W.presheaf.stalk (f z) →ₐ[L] P.presheaf.stalk z :=
    { m.hom with commutes' := DFunLike.congr_fun comm }
  refine ⟨g,?_,Flat.stalkMap f z,Scheme.SpecMap_stalkMap_fromSpecStalk f⟩
  let := m.hom.toAlgebra
  have : Algebra.FormallySmooth (W.presheaf.stalk (f z)) (P.presheaf.stalk z) :=
    Scheme.Hom.formallySmooth_stalkMap f z
  have : Algebra.FormallyUnramified (W.presheaf.stalk (f z)) (P.presheaf.stalk z) :=
    FormallyUnramified.stalkMap f z
  exact Algebra.FormallyEtale.of_formallyUnramified_and_formallySmooth

end HodgeAtoms
