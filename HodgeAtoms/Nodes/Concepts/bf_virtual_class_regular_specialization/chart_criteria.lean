module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_inputs

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_frame.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_square

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.split_matching
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.split_cover
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.base_change
public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack Order Opposite

open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory CategoryTheory.Limits
attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

/-- Both cone membership criteria hold on one family of affine split
frames and exactly the chart squares carrying those markings upstairs. -/

theorem regularSpecialization_chartCriteria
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
      ∀ (CE : ClosedSubstack hE.V₁.total)
        (U : AlgebraicVectorBundleTotalSpaceZeroSection X'.X hX' r₁
          (stackFiniteLocallyFree_pullback g.left hE.M₁))
        (R₀ : ClosedSubstack U.total),
      (∀ (Good : ∀ (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → hE.M₁.carrier.val.obj (op c.point)), Prop)
        (_ : ∀ c n w s, Good c n w s → IsConormalFrame hX.1 hB.1 E.presentation Q.differential (Q.iso.hom ≫ E.morphism) hE.M₁ b₁ c w s)
        (_ : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
        (y : hE.V₁.total.toSchPseudofunctor.CoGrothendieck),
        CE.objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve hE.δ Good ((Pseudofunctor.CoGrothendieck.map hE.V₁.proj).obj y) (hE.V₁.universal.1 (op y)) ∈
            Scheme.fppfTopology y.base) →
      (∀ (Good : ∀ (c : RelativeConeEmbeddingChart p'.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → (stackFiniteLocallyFree_pullback g.left hE.M₁).carrier.val.obj (op c.point)), Prop)
        (_ : ∀ c n w s, Good c n w s → IsPulledConormalFrame g.left j.left e
          hX.1 hX' hB.1 hB' E.presentation A' Q E.morphism hE.M₁ b₁ c w s)
        (_ : ∀ x : X'.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
        (y : U.total.toSchPseudofunctor.CoGrothendieck),
        R₀.objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve (stackFiniteLocallyFree_pullbackMap g.left hE.δ) Good ((Pseudofunctor.CoGrothendieck.map U.proj).obj y) (U.universal.1 (op y)) ∈
            Scheme.fppfTopology y.base) →
      let split := fun (X : StackInGroupoids.{0}) (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (Y : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) =>
        let R := structureSheafCommRing X.toSchPseudofunctor
        ∃ (k : ℕ)
          (ι : Fin k → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ Y.over Z))
          (π : Fin k → (Y.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z))),
          ∑ i, π i ≫ ι i = 𝟙 _
      let Good := fun (W : RelativeConeEmbeddingChart p.left) (n : ℕ)
        (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
        (s : Fin n → hE.M₁.carrier.val.obj (op W.point)) =>
        IsConormalFrame hX.1 hB.1 E.presentation Q.differential (Q.iso.hom ≫ E.morphism) hE.M₁ b₁ W w s ∧
        IsAffine W.U ∧ IsAffine W.P ∧
        split X.X (normalSheafChartEtaleObject W).object Q.zero
      let Upper := fun (C : RelativeConeEmbeddingChart p'.left) (n : ℕ)
        (v : letI := C.isClosedImmersion; Fin n → Γ(C.i.conormal.obj, ⊤))
        (u : Fin n → (stackFiniteLocallyFree_pullback g.left hE.M₁).carrier.val.obj (op C.point)) =>
        ∃ (W : RelativeConeEmbeddingChart p.left)
          (sq : RelativeChartSquare (g := g.left) (i := j.left) e W C (fun _ => True))
          (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
          (s : Fin n → hE.M₁.carrier.val.obj (op W.point)),
          Good W n w s ∧ v = (fun k => sq.conormalSection (w k)) ∧
            u = (fun k => hE.M₁.carrier.val.map sq.pointMap.op (s k))
      (∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
        ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
          ∃ W n w s, Good W n w s ∧ Nonempty (restrictPoint x f ⟶ W.point)) ∧
      (∀ x : X'.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
        ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
          ∃ C n v u, Upper C n v u ∧ Nonempty (restrictPoint x f ⟶ C.point)) ∧
      (∀ (y : hE.V₁.total.toSchPseudofunctor.CoGrothendieck),
        CE.objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve hE.δ Good ((Pseudofunctor.CoGrothendieck.map hE.V₁.proj).obj y) (hE.V₁.universal.1 (op y)) ∈
            Scheme.fppfTopology y.base) ∧
      (∀ (y : U.total.toSchPseudofunctor.CoGrothendieck),
        R₀.objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve (stackFiniteLocallyFree_pullbackMap g.left hE.δ) Upper ((Pseudofunctor.CoGrothendieck.map U.proj).obj y) (U.universal.1 (op y)) ∈
            Scheme.fppfTopology y.base) := by
  intro test X' B' g j hX' hB' A' Q b₁ CE U R₀ lower upper split Good Upper
  have cover := fun x => regularSpecialization_splitCover hX.1 hB.1
    (fun T t => ((sliceModel_baseChange p.left (Over.w p) hX.1 hX.2.2 hB.1).1 T t).2)
    E.presentation Q E.morphism hE.M₁ b₁ x
  obtain ⟨frames, lifts⟩ := regularSpecialization_splitMatching hX hB p t i hi E hE p' e
    cartesian hX' hB' A' Q b₁ Good (fun _ _ _ _ h => h.1) cover
  exact ⟨cover, lifts, lower Good (fun _ _ _ _ h => h.1) cover, upper Upper frames lifts⟩

end HodgeAtoms.Stack
