module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_inputs

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_frame.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_square

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack Order Opposite

attribute [local instance] smallEtaleHasDerivedCategory

theorem regularSpecialization_splitMatching
    {K : Type} [Field K]
    {X B T' T : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ c : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (t : StackOver.Hom B T) (i : StackOver.Hom T' T)
    (hi : IsStackRegularClosedImmersionOfCodimension c i.left)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
    (p' : StackOver.Hom
      (StackOver.twoFibreProduct (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t)
        i)
      (StackOver.twoFibreProduct t i))
    (e : ((StackOver.twoFibreProductFst (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i).left ≫
        p.left : (StackOver.twoFibreProduct (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i).X.toSchPseudofunctor ⟶
        B.X.toSchPseudofunctor) ≅
      p'.left ≫ (StackOver.twoFibreProductFst t i).left)
    (cartesian : IsObstructionBaseChangeSquare p p'
      (StackOver.twoFibreProductFst (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i)
      (StackOver.twoFibreProductFst t i) e) :
    let test : StackOver.Hom X T := @CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t
    let X' := StackOver.twoFibreProduct test i
    let B' := StackOver.twoFibreProduct t i
    let g : StackOver.Hom X' X := StackOver.twoFibreProductFst test i
    let j : StackOver.Hom B' B := StackOver.twoFibreProductFst t i
    ∀ (hX' : IsDeligneMumford X'.X) (hB' : IsAlgebraicStack B'.X)
      (A' : RelativeDmCotangentPresentation p'.left)
      (Q : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution))
      (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale hE.M₁) ≅ Q.neg.dual),
      ∀ (Good : ∀ (W : RelativeConeEmbeddingChart p.left) (n : ℕ)
        (_ : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
        (_ : Fin n → hE.M₁.carrier.val.obj (op W.point)), Prop),
      (∀ W n w s, Good W n w s →
        IsConormalFrame hX.1 hB.1 E.presentation Q.differential (Q.iso.hom ≫ E.morphism) hE.M₁ b₁ W w s) →
      (∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
        ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
          ∃ W n w s, Good W n w s ∧ Nonempty (restrictPoint x f ⟶ W.point)) →
      let Upper := fun (C : RelativeConeEmbeddingChart p'.left) (n : ℕ)
        (v : letI := C.isClosedImmersion; Fin n → Γ(C.i.conormal.obj, ⊤))
        (u : Fin n → (stackFiniteLocallyFree_pullback g.left hE.M₁).carrier.val.obj (op C.point)) =>
        ∃ (W : RelativeConeEmbeddingChart p.left)
          (sq : RelativeChartSquare (g := g.left) (i := j.left) e W C (fun _ => True))
          (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
          (s : Fin n → hE.M₁.carrier.val.obj (op W.point)),
          Good W n w s ∧ v = (fun k => sq.conormalSection (w k)) ∧
            u = (fun k => hE.M₁.carrier.val.map sq.pointMap.op (s k))
      (∀ C n v u, Upper C n v u → IsPulledConormalFrame g.left j.left e
        hX.1 hX' hB.1 hB' E.presentation A' Q E.morphism hE.M₁ b₁ C v u) ∧
      (∀ x : X'.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
        ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
          ∃ C n v u, Upper C n v u ∧ Nonempty (restrictPoint x f ⟶ C.point)) := by
  intro test X' B' g j hX' hB' A' Q b₁ Good frames cover Upper
  obtain ⟨lift, base, -⟩ := regularSpecialization_chartInputs hX hB p t i hi E hE p' e cartesian Q b₁
  refine ⟨?_, ?_⟩
  · rintro C n v u ⟨W, sq, w, s, hw, rfl, rfl⟩
    exact (isPulledConormalFrame_iff g.left j.left e hX.1 hX' hB.1 hB' E.presentation A'
      Q E.morphism hE.M₁ b₁ C _ _).mpr
        (IsConormalFrame.map_square hX.1 hX' hB.1 hB' E.presentation A'
          Q E.morphism hE.M₁ b₁ sq w s (frames W _ w s hw))
  · refine exists_pulledConormalFrame_cover lift base (by intros; trivial) hX.1 hX' hB.1 hB'
      E.presentation A' Q E.morphism hE.M₁ b₁ Good frames Upper ?_ cover
    exact fun W _ sq _ w s hw _ => ⟨W, sq, w, s, hw, rfl, rfl⟩

end HodgeAtoms.Stack
