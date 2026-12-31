module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DenseSubsiteModules
public import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentDenseSubsite
public import StacksFrontier.AlgebraicGeometry.Spaces.SheafOfModulesRestrictScalarsCongr
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedPoint
import StacksFrontier.AlgebraicGeometry.FormalGeometry.DerivedCompletionRinged.ExtendedCech

public noncomputable section

open CategoryTheory Opposite Limits

namespace HodgeAtoms

universe w u₁ v₁ u₂ v₂

/-- Quasi-coherence of a sheaf of modules reflects along restriction to a dense subsite:
if the restriction of `M` along a dense subsite `v : (C, J) ⥤ (C', K)` is quasi-coherent,
then `M` is quasi-coherent on `(C', K)`. -/
theorem isQuasicoherent_of_moduleRestriction
    {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
    (J : GrothendieckTopology C) (K : GrothendieckTopology C')
    (v : C ⥤ C') [v.IsDenseSubsite J K] (R : Sheaf K RingCat.{w})
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ Y : C', HasSheafify (K.over Y) AddCommGrpCat.{w}]
    [∀ Y : C', (K.over Y).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (hEq : ∀ X : C,
      letI : (Over.post (X := X) v).IsDenseSubsite (J.over X) (K.over (v.obj X)) :=
        Stacks.Sites.overPost_isDenseSubsite (J := J) (K := K) v X
      ((Over.post (X := X) v).sheafPushforwardContinuous AddCommGrpCat.{w}
        (J.over X) (K.over (v.obj X))).IsEquivalence)
    (M : SheafOfModules.{w} R)
    (hM : ((Stacks.DenseSubsiteModules.moduleRestriction J K v R).obj M).IsQuasicoherent) :
    M.IsQuasicoherent := by
  let q : ((Stacks.DenseSubsiteModules.moduleRestriction J K v R).obj M).QuasicoherentData :=
    hM.nonempty_quasicoherentData.some
  refine (SheafOfModules.QuasicoherentData.isQuasicoherent (M := M)
    { I := q.I
      X := fun i => v.obj (q.X i)
      coversTop := fun Y => by
        have hcd : v.IsCoverDense K := Functor.IsDenseSubsite.isCoverDense J K v
        refine K.transitive (hcd.is_cover Y) _ ?_
        rintro Z f ⟨⟨U, g, h, _⟩⟩
        have hcovU : Sieve.functorPushforward v (Sieve.ofObjects q.X U) ∈ K (v.obj U) :=
          (Functor.IsDenseSubsite.functorPushforward_mem_iff (J := J) (K := K) (G := v)).mpr
            (q.coversTop U)
        refine K.superset_covering ?_ (K.pullback_stable g hcovU)
        intro W a ha
        rcases ha with ⟨V, b, c, ⟨i, ⟨d⟩⟩, _⟩
        exact ⟨i, ⟨c ≫ v.map d⟩⟩
      presentation := fun i => by
        let U := q.X i
        haveI : (Over.post (X := U) v).IsDenseSubsite (J.over U) (K.over (v.obj U)) :=
          Stacks.Sites.overPost_isDenseSubsite (J := J) (K := K) v U
        haveI := hEq U
        let e := Stacks.DenseSubsiteModules.moduleRestrictionEquivalence
          (J.over U) (K.over (v.obj U)) (Over.post (X := U) v) (R.over (v.obj U))
        have hP : (e.functor.obj (M.over (v.obj U))).Presentation := q.presentation i
        exact (hP.map e.inverse (e.unitIso.app (SheafOfModules.unit (R.over (v.obj U))))).ofIsIso
          (e.unitIso.app (M.over (v.obj U))).inv })

/-- Quasi-coherence of a sheaf of modules reflects along restriction of scalars by an
isomorphism of sheaves of rings. -/
theorem isQuasicoherent_of_restrictScalars_iso
    {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    {S R : Sheaf J RingCat.{w}} (φ : S ≅ R)
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (M : SheafOfModules.{w} R)
    (hM : ((SheafOfModules.restrictScalars.{w} φ.hom).obj M).IsQuasicoherent) :
    M.IsQuasicoherent := by
  let q : ((SheafOfModules.restrictScalars.{w} φ.hom).obj M).QuasicoherentData :=
    hM.nonempty_quasicoherentData.some
  refine (SheafOfModules.QuasicoherentData.isQuasicoherent (M := M)
    { I := q.I
      X := q.X
      coversTop := q.coversTop
      presentation := fun i => by
        let U := q.X i
        let φU : S.over U ≅ R.over U := (J.overPullback RingCat.{w} U).mapIso φ
        let e : SheafOfModules.{w} (R.over U) ≌ SheafOfModules.{w} (S.over U) :=
          Stacks.Sheaves.RingedPoint.restrictScalarsEquivalenceOfIso φU.symm
        have hP : (e.functor.obj (M.over U)).Presentation := q.presentation i
        exact (hP.map e.inverse
          (Stacks.SheafOfModules.unitIsoRestrictScalarsUnit φU.symm)).ofIsIso
          (e.unitIso.app (M.over U)).inv })

/-- Quasi-coherence of a sheaf of modules reflects along `SheafOfModules.pushforward`
for a dense subsite `v : (C, J) ⥤ (C', K)` and an isomorphism of ring sheaves
`φ : S ≅ ringRestriction J K v R`. -/
theorem isQuasicoherent_of_dense_pushforward
    {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
    (J : GrothendieckTopology C) (K : GrothendieckTopology C')
    (v : C ⥤ C') [v.IsDenseSubsite J K]
    {S : Sheaf J RingCat.{w}} {R : Sheaf K RingCat.{w}}
    (φ : S ≅ Stacks.DenseSubsiteModules.ringRestriction J K v R)
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ Y : C', HasSheafify (K.over Y) AddCommGrpCat.{w}]
    [∀ Y : C', (K.over Y).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (hEq : ∀ X : C,
      letI : (Over.post (X := X) v).IsDenseSubsite (J.over X) (K.over (v.obj X)) :=
        Stacks.Sites.overPost_isDenseSubsite (J := J) (K := K) v X
      ((Over.post (X := X) v).sheafPushforwardContinuous AddCommGrpCat.{w}
        (J.over X) (K.over (v.obj X))).IsEquivalence)
    (M : SheafOfModules.{w} R)
    (hM : ((SheafOfModules.pushforward.{w} (F := v) φ.hom).obj M).IsQuasicoherent) :
    M.IsQuasicoherent :=
  isQuasicoherent_of_moduleRestriction J K v R hEq M
    (isQuasicoherent_of_restrictScalars_iso φ _ hM)

end HodgeAtoms
