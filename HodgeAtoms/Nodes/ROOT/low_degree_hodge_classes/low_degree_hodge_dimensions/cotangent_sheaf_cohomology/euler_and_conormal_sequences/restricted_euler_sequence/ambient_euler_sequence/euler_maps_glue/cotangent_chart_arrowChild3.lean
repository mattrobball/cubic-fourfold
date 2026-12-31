module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

public section

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open CategoryTheory.Limits
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

/-- The Euler column on chart `Uⱼ` for `i ≠ j`: the `𝒪`-linear map from the transported unit sheaf into the sum of six copies of the native `𝒪(-1)` sheaf, sending `1` to `(eᵢ - uᵢⱼ eⱼ) ℓⱼ`.
The frame `ℓⱼ` is the explicit library frame `TauCeti.SheafOfModules.freePUnitIsoUnit _ ≪≫ Proj.twistingSheaf.chartIso (-1) (X j) _ U le_rfl`, not a choice from an existence theorem. The specialization to `ℂ` is because the graded ring here is `A = ℂ[X₀,…,X₅]` (the `homogeneousSubmodule` over `ℂ`), so `MvPolynomial.isHomogeneous_X` is applied over `ℂ`. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrow.child3"]
def cotangentChartColumn (j : Fin 6) (i : {i : Fin 6 // i ≠ j}) :
    (Scheme.Modules.overEquiv (Proj.basicOpen A (MvPolynomial.X j))).functor.obj
        (SheafOfModules.unit
          (Sheaf.over (Proj A).ringCatSheaf (Proj.basicOpen A (MvPolynomial.X j)))) ⟶
      (∐ fun (_ : Fin 6) =>
        (Scheme.Modules.overEquiv (Proj.basicOpen A (MvPolynomial.X j))).functor.obj
          (SheafOfModules.over (Proj.twistingSheaf A (-1))
            (Proj.basicOpen A (MvPolynomial.X j)))) :=
  let P : Scheme := Proj A
  let U := Proj.basicOpen A (MvPolynomial.X j)
  let R := P.ringCatSheaf
  let S := R.over U
  let T := Proj.twistingSheaf A (-1 : ℤ)
  let E := Scheme.Modules.overEquiv U
  let TOver := T.over U
  let TLocal := E.functor.obj TOver
  let target := ∐ fun (_ : Fin 6) => TLocal
  let ratioSection (k : Fin 6) : (SheafOfModules.unit S).sections :=
    let awayRatio : HomogeneousLocalization.Away A (MvPolynomial.X j) :=
      if _ : k = j then 1 else
        HomogeneousLocalization.Away.mk A
          ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X j)).2
            (MvPolynomial.isHomogeneous_X (R := ℂ) j))
          1 (MvPolynomial.X k)
          ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X k)).2
            (MvPolynomial.isHomogeneous_X (R := ℂ) k))
    let ratio : R.1.obj (op U) :=
      (Proj.awayToSection A (MvPolynomial.X j)).hom awayRatio
    (SheafOfModules.unit S).val.sectionsMk
      (fun X => (R.1.map (op X.unop.hom)).hom ratio)
      (by
        intro X Y f
        change ((R.1.map (op X.unop.hom) ≫ R.1.map (op f.unop.left)).hom ratio) = _
        rw [← Functor.map_comp]
        congr 1)
  let mulOver (k : Fin 6) : SheafOfModules.unit S ⟶ SheafOfModules.unit S :=
    (SheafOfModules.unit S).unitHomEquiv.symm (ratioSection k)
  let mulLocal (k : Fin 6) := E.functor.map (mulOver k)
  let f : MvPolynomial (Fin 6) ℂ := MvPolynomial.X j
  let hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 f).2 (MvPolynomial.isHomogeneous_X ℂ j)
  let twistFrame := TauCeti.SheafOfModules.freePUnitIsoUnit S ≪≫
    Proj.twistingSheaf.chartIso (-1 : ℤ) f hf U le_rfl
  let ellOver := SheafOfModules.ιFree PUnit.unit ≫ twistFrame.hom
  let ellLocal := E.functor.map ellOver
  let incl (k : Fin 6) := Sigma.ι (fun (_ : Fin 6) => TLocal) k
  (ellLocal ≫ incl i.1) - (mulLocal i.1 ≫ ellLocal ≫ incl j)

end
