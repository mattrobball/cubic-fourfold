module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Node.BranchSequence
public import TauCeti.AlgebraicGeometry.AffineSpace.Line
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.NodeAlgebra
namespace HodgeAtoms

/-- Each punctured coordinate branch in a split node has schematic closure
a closed affine line, smooth of relative dimension one over any étale base. -/
theorem bigJFixed_cut_standard (R : Type) [CommRing R] {S : Scheme.{0}}
    (g : Spec (.of R) ⟶ S) [Etale g] (i : Fin 2) :
    let A := NodeAlgebra R 0
    let x := coord (0 : R) i
    let d := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away x)))
    ∃ l : Spec (.of (Polynomial R)) ⟶ Spec (.of A), IsClosedImmersion l ∧
      l.ker = d.ker ∧ SmoothOfRelativeDimension 1 (l ≫ Spec.algebraMap R A ≫ g) := by
  intro A x d
  let b : A →ₐ[R] Polynomial R :=
    (if i = 0 then AlgHom.fst R (Polynomial R) (Polynomial R)
    else AlgHom.snd R (Polynomial R) (Polynomial R)).comp (branchMap R)
  have bx : b x = Polynomial.X := by
    fin_cases i
    · exact congrArg Prod.fst (branchMap_coord_zero R)
    · exact congrArg Prod.snd (branchMap_coord_one R)
  have sur : Function.Surjective b := by
    intro p
    obtain ⟨z,hz⟩ := (mem_range_branchMap_iff R (p,p)).mpr rfl
    change branchMap R z = (p,p) at hz
    exact ⟨z,by fin_cases i <;> simp [b,hz]⟩
  have ker : RingHom.ker b.toRingHom = RingHom.ker (algebraMap A (Localization.Away x)) := by
    ext z
    rw [RingHom.mem_ker, RingHom.mem_ker, IsLocalization.map_eq_zero_iff (Submonoid.powers x)]
    change b z = 0 ↔ _
    constructor
    · intro hz
      refine ⟨⟨x,1,pow_one x⟩,?_⟩
      change x * z = 0
      apply branchMap_injective R
      rw [map_mul,map_zero]
      fin_cases i <;> simp [b,x] at hz ⊢ <;> ext <;> simp [hz]
    · rintro ⟨⟨_,n,rfl⟩,hn⟩
      change x ^ n * z = 0 at hn
      apply (Polynomial.isRegular_X.pow n).left
      simpa only [map_mul,map_pow,bx,map_zero,mul_zero] using congrArg b hn
  let l := Spec.map (CommRingCat.ofHom b.toRingHom)
  refine ⟨l,IsClosedImmersion.spec_of_surjective _ sur,?_,?_⟩
  · unfold l d
    rw [Stacks.AlgebraicGeometry.Scheme.ker_SpecMap,Stacks.AlgebraicGeometry.Scheme.ker_SpecMap,
      CommRingCat.hom_ofHom,CommRingCat.hom_ofHom,ker]
  have fac : l ≫ Spec.algebraMap R A = Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) := by
    unfold l Spec.algebraMap
    rw [← Spec.map_comp]
    congr 1
    ext r : 2
    exact b.commutes r
  rw [← Category.assoc,fac]
  have := smoothOfRelativeDimension_SpecMap_algebraMap_polynomial R
  have : SmoothOfRelativeDimension 0 g := (Etale.iff_smoothOfRelativeDimension_zero g).mp inferInstance
  exact Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.comp_relativeDimension_zero _ _ _

end HodgeAtoms
