module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

variable {A B A' B' : Type*}
  [Category A] [Abelian A] [HasDerivedCategory A]
  [Category B] [Abelian B] [HasDerivedCategory B]
  [Category A'] [Abelian A'] [HasDerivedCategory A']
  [Category B'] [Abelian B'] [HasDerivedCategory B']

/-- The degree-one base-change maps of a short exact sequence induce the comparison
of the two-term cones, compatible with the derived index isomorphisms. -/
@[blueprint "short_exact_sequence_index_comparison"]
def shortExactSequenceIndexComparison
    (R : DerivedCategory A ⥤ DerivedCategory B) [R.CommShift ℤ]
    (R' : DerivedCategory A' ⥤ DerivedCategory B')
    (pull : B ⥤ B') [pull.Additive]
    (sourceChange : DerivedCategory A ⥤ DerivedCategory A')
    (targetChange : DerivedCategory B ⥤ DerivedCategory B')
    (baseChange : R ⋙ targetChange ⟶ sourceChange ⋙ R')
    (cochainChange : DerivedCategory.Q ⋙ targetChange ⟶
      pull.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (S : ShortComplex A) (hS : S.ShortExact)
    {H' F' V' : A'} (ι' : H' ⟶ F')
    (compareH : sourceChange.obj ((DerivedCategory.singleFunctor A 0).obj S.X₁) ⟶
      (DerivedCategory.singleFunctor A' 0).obj H')
    (compareF : sourceChange.obj ((DerivedCategory.singleFunctor A 0).obj S.X₂) ⟶
      (DerivedCategory.singleFunctor A' 0).obj F')
    (compareV : sourceChange.obj ((DerivedCategory.singleFunctor A 0).obj S.X₃) ⟶
      (DerivedCategory.singleFunctor A' 0).obj V')
    {K' E' : DerivedCategory B'} (resolution' : K' ≅ E') : Prop :=
  let single := DerivedCategory.singleFunctor A 0
  let single' := DerivedCategory.singleFunctor A' 0
  let h₁ := DerivedCategory.homologyFunctor B 1
  let h₁' := DerivedCategory.homologyFunctor B' 1
  let firstImage := single ⋙ R ⋙ h₁
  let firstImage' := single' ⋙ R' ⋙ h₁'
  let single₁ := HomologicalComplex.single B (ComplexShape.up ℤ) 1
  let single₁' := HomologicalComplex.single B' (ComplexShape.up ℤ) 1
  let d := firstImage.map S.f
  let d' := firstImage'.map ι'
  let cone := CochainComplex.mappingCone.triangle (single₁.map d)
  let K := cone.obj₃
  let Kcochain' := CochainComplex.mappingCone (single₁'.map d')
  ∃ (hK' : DerivedCategory.Q.obj Kcochain' = K')
    (hE' : R'.obj (single'.obj V') = E')
    (homologyComparison : h₁ ⋙ pull ≅ targetChange ⋙ h₁')
    (hp : pull.PreservesHomology),
    letI := hp
    (∀ C : CochainComplex B ℤ,
      let C' := (pull.mapHomologicalComplex (ComplexShape.up ℤ)).obj C
      homologyComparison.hom.app (DerivedCategory.Q.obj C) ≫ h₁'.map (cochainChange.app C) ≫
          (DerivedCategory.homologyFunctorFactors B' 1).hom.app C' =
        pull.map ((DerivedCategory.homologyFunctorFactors B 1).hom.app C) ≫
          ((C.sc 1).mapHomologyIso pull).inv) ∧
    let compare (M : A) :=
      homologyComparison.hom.app (R.obj (single.obj M)) ≫
        h₁'.map (baseChange.app (single.obj M))
    let a₀ := compare S.X₁ ≫ h₁'.map (R'.map compareH)
    let a₁ := compare S.X₂ ≫ h₁'.map (R'.map compareF)
    IsIso a₀ ∧ IsIso a₁ ∧ pull.map d ≫ a₁ = a₀ ≫ d' ∧
    ∃ indexTriangle : (DerivedCategory.Q : CochainComplex B ℤ ⥤
          DerivedCategory B).mapTriangle.obj cone ≅ R.mapTriangle.obj hS.singleTriangle,
      let resolution := (Pretriangulated.Triangle.π₃
        (C := DerivedCategory B)).mapIso indexTriangle
      (h₁.map indexTriangle.hom.hom₁ =
        (DerivedCategory.singleFunctorCompHomologyFunctorIso B 1).hom.app (firstImage.obj S.X₁)) ∧
      (h₁.map indexTriangle.hom.hom₂ =
        (DerivedCategory.singleFunctorCompHomologyFunctorIso B 1).hom.app (firstImage.obj S.X₂)) ∧
      let pullC := pull.mapHomologicalComplex (ComplexShape.up ℤ)
      let ν := HomologicalComplex.singleMapHomologicalComplex pull (ComplexShape.up ℤ) 1
      let a := ν.hom.app (firstImage.obj S.X₁) ≫ single₁'.map a₀
      let b := ν.hom.app (firstImage.obj S.X₂) ≫ single₁'.map a₁
      ∃ w : pullC.map (single₁.map d) ≫ b = a ≫ single₁'.map d',
        let restriction :
            targetChange.obj ((DerivedCategory.Q (C := B)).obj K) ⟶
              (DerivedCategory.Q (C := B')).obj Kcochain' :=
          cochainChange.app K ≫ (DerivedCategory.Q (C := B')).map
            ((CochainComplex.mappingCone.mapHomologicalComplexIso (single₁.map d) pull).hom ≫
              CochainComplex.mappingCone.map (pullC.map (single₁.map d)) (single₁'.map d') a b w)
        IsIso restriction ∧
        restriction ≫ eqToHom hK' ≫ resolution'.hom =
          targetChange.map resolution.hom ≫ baseChange.app (single.obj S.X₃) ≫
            R'.map compareV ≫ eqToHom hE'

end HodgeAtoms
