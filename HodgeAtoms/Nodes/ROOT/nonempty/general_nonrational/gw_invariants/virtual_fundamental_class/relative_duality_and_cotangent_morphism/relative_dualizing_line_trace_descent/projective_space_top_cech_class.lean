module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.CategoryTheory TauCeti.AlgebraicGeometry.Scheme.Modules
open SymmetricAlgebra (ι)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule ι_mem_homogeneousSubmodule)

namespace HodgeAtoms

universe u

/-- The class of the fraction with numerator one and denominator the product of the
ordered homogeneous coordinates, on the full standard affine intersection. -/
@[blueprint "projective_space_top_cech_class"]
noncomputable def projectiveSpaceTopCechClass
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M) :
    Cohomology (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))) n := by
  classical
  let A := homogeneousSubmodule R M
  let I := ULift.{u} (Fin (n + 1))
  let x (i : I) := ι R M (b i)
  let U (i : I) := Proj.basicOpen A (x i)
  let F := Proj.twistingSheaf A (-(n + 1 : ℤ))
  let P := ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj F).obj
  let K := (strictMonoCechComplexFunctor U).obj P
  have hx (i : I) : x i ∈ A 1 := ι_mem_homogeneousSubmodule R M _
  have hprod (s : Finset I) : (∏ i ∈ s, x i) ∈ A s.card := by
    simpa using SetLike.prod_mem_graded A (fun _ ↦ 1) (fun i ↦ x i) (F := s) (fun i _ ↦ hx i)
  have hOpen (s : Finset I) : Proj.basicOpen A (∏ i ∈ s, x i) = s.inf U := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Proj.basicOpen_mul, ih, Finset.inf_insert]
  have hAffine (s : Finset I) (hs : s.Nonempty) : IsAffineOpen (s.inf U) := by
    rw [← hOpen]
    exact Proj.isAffineOpen_basicOpen A _ (hprod s) (Finset.card_pos.mpr hs)
  have hcover : ⨆ i, U i = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M b b.span_eq
  let q := ∏ i : I, x i
  have hq : q ∈ A (n + 1) := by simpa [q, I] using hprod Finset.univ
  let z : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ K.X n :=
    strictMonoCechComplexLift U P fun a ↦ by
      have ha : Function.Surjective a.1 := by
        have h := Finite.surjective_of_injective (f := fun j ↦ (a.1 j).down)
          (ULift.down_injective.comp a.2.injective)
        intro i
        obtain ⟨j, hj⟩ := h i.down
        exact ⟨j, ULift.down_injective hj⟩
      let V := ∏ᶜ fun j ↦ U (a.1 j)
      have hV : V ≤ Proj.basicOpen A q := by
        change V ≤ Proj.basicOpen A (∏ i ∈ Finset.univ, x i)
        rw [hOpen]
        apply Finset.le_inf
        intro i _
        obtain ⟨j, rfl⟩ := ha i
        exact (Limits.Pi.π (fun j ↦ U (a.1 j)) j).le
      let frac := Proj.twistingSheaf.const (𝒜 := A) (n := -(n + 1 : ℤ))
        (i := n + 1) (j := 0) (by push_cast; omega) 1 q SetLike.GradedOne.one_mem hq V hV
      exact AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun k : ULift.{u} ℤ ↦ k.down • frac)
        (fun a b ↦ add_zsmul frac a.down b.down))
  have hz : z ≫ K.d n (n + 1) = 0 := by
    exact (isZero_strictMonoCechComplexFunctor_obj_X U (n := n + 1)
      (by simp [I]) P).eq_of_tgt _ _
  let c := (K.liftCycles' z (n + 1) (by simp) hz ≫ K.homologyπ n) (ULift.up (1 : ℤ))
  let full := strictMonoCechComplexHomotopyEquiv U P
  exact (AlgebraicGeometry.Scheme.Modules.homologyCechComplexIsoCohomology U hAffine hcover F n).hom
    (HomologicalComplex.homologyMap full.inv n c)

end HodgeAtoms
