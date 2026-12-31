module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import Oka.AlgebraicGeometry.ProjectiveSpace.Hyperplane

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp pullbackCongr pullbackObjUnitIso)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule ι_mem_homogeneousSubmodule projToSpec)

namespace HodgeAtoms

universe u

/-- On the standard affine chart of a homogeneous coordinate, the map on sections induced by
a base change of projective spaces sends the chart section of the source to the chart section of
the target. -/
theorem proj_appLE_awayToSection_eq
    {R M R' M' : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [CommRing R'] [AddCommGroup M'] [Module R' M'] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    (b' : Module.Basis (ULift.{u} (Fin (n + 1))) R' M')
    (ψ : homogeneousSubmodule R M →+*ᵍ homogeneousSubmodule R' M')
    (hψ : HomogeneousIdeal.irrelevant (homogeneousSubmodule R' M') ≤
      HomogeneousIdeal.map ψ (HomogeneousIdeal.irrelevant (homogeneousSubmodule R M)))
    (hψb : ∀ j : ULift.{u} (Fin (n + 1)),
      ψ (SymmetricAlgebra.ι R M (b j)) = SymmetricAlgebra.ι R' M' (b' j))
    (i : Fin (n + 1)) (j : Fin n)
    (hle : Proj.basicOpen (homogeneousSubmodule R' M')
        (SymmetricAlgebra.ι R' M' (b' (ULift.up i))) ≤
      (Proj.map ψ hψ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M)
        (SymmetricAlgebra.ι R M (b (ULift.up i)))) :
    let A := homogeneousSubmodule R M
    let P := Proj A
    let A' := homogeneousSubmodule R' M'
    let P' := Proj A'
    let x : Fin (n + 1) → SymmetricAlgebra R M := fun k =>
      SymmetricAlgebra.ι R M (b (ULift.up k))
    let hx : ∀ k, x k ∈ A 1 := fun k =>
      ι_mem_homogeneousSubmodule R M (b (ULift.up k))
    let x' : Fin (n + 1) → SymmetricAlgebra R' M' := fun k =>
      SymmetricAlgebra.ι R' M' (b' (ULift.up k))
    let hx' : ∀ k, x' k ∈ A' 1 := fun k =>
      ι_mem_homogeneousSubmodule R' M' (b' (ULift.up k))
    let U := Proj.basicOpen A (x i)
    let U' := Proj.basicOpen A' (x' i)
    let y : Fin n → Γ(P, U) := fun k =>
      (Proj.awayToSection A (x i))
        (HomogeneousLocalization.Away.mk A (hx i) 1 (x (i.succAbove k))
          (by simpa using hx _))
    let y' : Fin n → Γ(P', U') := fun k =>
      (Proj.awayToSection A' (x' i))
        (HomogeneousLocalization.Away.mk A' (hx' i) 1 (x' (i.succAbove k))
          (by simpa using hx' _))
    (ConcreteCategory.hom (Scheme.Hom.appLE (Proj.map ψ hψ) U U' hle)) (y j) = y' j := by
  intro A P A' P' x hx x' hx' U U' y y'
  have happ := AlgebraicGeometry.Proj.appLE_awayToSection_of_eq (𝒜 := A) (ℬ := A')
    ψ hψ (hx i) (hψb (ULift.up i)) hle
    (HomogeneousLocalization.Away.mk A (hx i) 1 (x (i.succAbove j))
      (by simpa using hx _))
  have hz : HomogeneousLocalization.map ψ (P := .powers (x i))
      (Q := .powers (x' i))
      (by rintro _ ⟨m, rfl⟩; refine ⟨m, ?_⟩; change x' i ^ m = ψ (SymmetricAlgebra.ι R M (b (ULift.up i)) ^ m); rw [map_pow, hψb (ULift.up i)])
      (HomogeneousLocalization.Away.mk A (hx i) 1 (x (i.succAbove j))
        (by simpa using hx _)) =
      HomogeneousLocalization.Away.mk A' (hx' i) 1 (x' (i.succAbove j))
        (by simpa using hx' _) := by
    simp only [HomogeneousLocalization.Away.mk, HomogeneousLocalization.map_mk]
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.val_mk]
    dsimp only [x, x']
    congr 1
    · rw [hψb (ULift.up (i.succAbove j))]
    · apply Subtype.ext
      change ψ (SymmetricAlgebra.ι R M (b (ULift.up i)) ^ 1) =
        SymmetricAlgebra.ι R' M' (b' (ULift.up i)) ^ 1
      rw [map_pow, hψb (ULift.up i)]
  dsimp only [y, y']
  rw [happ]
  rw [hz]

/-- The chosen top differential isomorphism of projective space has the normalized chart value
from `projectiveSpaceDifferentialTwist` at each standard affine chart. -/
theorem projectiveSpaceDifferentialTwist_chosen_spec
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M) (i : Fin (n + 1)) :
    let A := homogeneousSubmodule R M
    let P := Proj A
    let S := Spec (CommRingCat.of R)
    let p := projToSpec R M
    let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
        S.sheaf P.sheaf).symm ⟨p.c⟩
    let ω := PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom
    let sheafify := PresheafOfModules.sheafificationAdjunction (𝟙 P.ringCatSheaf.obj)
    let Ω := (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj ω
    let d := (PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' α.hom).postcomp
      (sheafify.unit.app ω)
    let x (j : Fin (n + 1)) := SymmetricAlgebra.ι R M (b (ULift.up j))
    let hx (j : Fin (n + 1)) : x j ∈ A 1 := ι_mem_homogeneousSubmodule R M _
    let U := Proj.basicOpen A (x i)
    let y (j : Fin n) : Γ(P, U) :=
      (Proj.awayToSection A (x i))
        (HomogeneousLocalization.Away.mk A (hx i) 1 (x (i.succAbove j))
          (by simpa using hx _))
    let V := PresheafOfModulesOfCommRing.obj (R := P.presheaf) Ω.val (op U)
    let v := ModuleCat.exteriorPower.mk (M := V) (n := n) (fun j : Fin n => d.d (y j))
    let unit := (PresheafOfModules.sheafificationAdjunction (𝟙 P.ringCatSheaf.obj)).unit.app
      ((PresheafOfModulesOfCommRing.exteriorPower n).obj Ω.val)
    let wedge := (SheafOfModules.exteriorPowerIso n Ω).inv.val.app (op U)
      (unit.app (op U) v)
    let gen := Proj.twistingSheaf.const (𝒜 := A) (n := -(n + 1 : ℤ))
      (i := n + 1) (j := 0) (by push_cast; omega) 1 (x i ^ (n + 1))
      SetLike.GradedOne.one_mem
      (by simpa using SetLike.pow_mem_graded (n + 1) (hx i))
      U (by dsimp [U]; rw [Proj.basicOpen_pow _ _ _ (by omega)])
    (ConcreteCategory.hom
      ((ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose.hom.val.app
        (op U)))
      wedge = (-1 : ℤ) ^ (i : ℕ) • gen := by
  intro A P S p α ω sheafify Ω d x hx U y V v unit wedge gen
  exact (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose_spec i

end HodgeAtoms

