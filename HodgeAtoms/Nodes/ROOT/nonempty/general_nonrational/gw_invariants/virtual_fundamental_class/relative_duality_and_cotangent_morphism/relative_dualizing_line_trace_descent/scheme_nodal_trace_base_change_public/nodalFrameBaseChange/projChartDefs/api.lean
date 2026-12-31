module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp pullbackCongr pullbackObjUnitIso)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule ι_mem_homogeneousSubmodule projToSpec)

namespace HodgeAtoms

universe u

/-- The standard affine chart of the `i`-th homogeneous coordinate of projective space, as a transparent abbreviation for chart computations. -/
noncomputable abbrev projChartU
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M) (i : Fin (n + 1)) :
    (Proj (homogeneousSubmodule R M)).Opens :=
  Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b (ULift.up i)))

/-- The chart coordinate section `x_j / x_i` on the `i`-th standard affine chart, as a transparent abbreviation. -/
noncomputable abbrev projChartY
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M) (i : Fin (n + 1)) (j : Fin n) :
    Γ(Proj (homogeneousSubmodule R M), projChartU n b i) :=
  let x (k : Fin (n + 1)) := SymmetricAlgebra.ι R M (b (ULift.up k))
  let hx (k : Fin (n + 1)) : x k ∈ homogeneousSubmodule R M 1 :=
    ι_mem_homogeneousSubmodule R M _
  (Proj.awayToSection (homogeneousSubmodule R M) (x i))
    (HomogeneousLocalization.Away.mk (homogeneousSubmodule R M) (hx i) 1
      (x (i.succAbove j)) (by simpa using hx _))

/-- The wedge of the coordinate differentials on the `i`-th standard affine chart, as a transparent abbreviation. -/
noncomputable abbrev projChartWedge
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M) (i : Fin (n + 1)) :
    Γ((SheafOfModules.exteriorPower (Proj (homogeneousSubmodule R M)).sheaf n).obj
      (schemeDifferentialPair (projToSpec R M)).1, projChartU n b i) :=
  let P := Proj (homogeneousSubmodule R M)
  let Ω := (schemeDifferentialPair (projToSpec R M)).1
  let d := (schemeDifferentialPair (projToSpec R M)).2
  let U := projChartU n b i
  let V := PresheafOfModulesOfCommRing.obj (R := P.presheaf) Ω.val (op U)
  let v := ModuleCat.exteriorPower.mk (M := V) (n := n)
    (fun j : Fin n => d.d (projChartY n b i j))
  let unit := (PresheafOfModules.sheafificationAdjunction (𝟙 P.ringCatSheaf.obj)).unit.app
    ((PresheafOfModulesOfCommRing.exteriorPower n).obj Ω.val)
  (SheafOfModules.exteriorPowerIso n Ω).inv.val.app (op U) (unit.app (op U) v)

/-- The standard generator of the twisting sheaf on the `i`-th affine chart, as a transparent abbreviation. -/
noncomputable abbrev projChartGen
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M) (i : Fin (n + 1)) :
    Γ(Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)), projChartU n b i) :=
  let x := SymmetricAlgebra.ι R M (b (ULift.up i))
  let hx : x ∈ homogeneousSubmodule R M 1 := ι_mem_homogeneousSubmodule R M _
  Proj.twistingSheaf.const (𝒜 := homogeneousSubmodule R M) (n := -(n + 1 : ℤ))
    (i := n + 1) (j := 0) (by push_cast; omega) 1 (x ^ (n + 1))
    SetLike.GradedOne.one_mem (by simpa using SetLike.pow_mem_graded (n + 1) hx)
    (projChartU n b i)
    (by dsimp only [projChartU]; rw [Proj.basicOpen_pow _ _ _ (by omega)])

/-- The chart normalization condition of `projectiveSpaceDifferentialTwist`. -/
abbrev ProjTwistChartNorm
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    (e : (SheafOfModules.exteriorPower (Proj (homogeneousSubmodule R M)).sheaf n).obj
        (schemeDifferentialPair (projToSpec R M)).1 ≅
      Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))) : Prop :=
  ∀ i : Fin (n + 1),
    (ConcreteCategory.hom (e.hom.val.app (op (projChartU n b i))))
      (projChartWedge n b i) = (-1 : ℤ) ^ (i : ℕ) • projChartGen n b i

/-- Uniqueness characterization of the chosen top differential isomorphism in terms of the named
chart wedge and generator. -/
theorem projectiveSpaceDifferentialTwist_unique
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    (e : (SheafOfModules.exteriorPower (Proj (homogeneousSubmodule R M)).sheaf n).obj
        (schemeDifferentialPair (projToSpec R M)).1 ≅
      Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))
    (he : ProjTwistChartNorm n b e) :
    e = (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose := by
  obtain ⟨e₀, he₀, huniq⟩ := projectiveSpaceDifferentialTwist n b
  have hchoice : (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose = e₀ :=
    huniq _ ((ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose_spec)
  have heq : e = e₀ := by
    apply huniq e
    intro i
    dsimp only
    have h := he i
    simp only [ProjTwistChartNorm, projChartU, projChartWedge, projChartGen, projChartY]
      at h ⊢
    exact h
  exact heq.trans hchoice.symm

end HodgeAtoms
