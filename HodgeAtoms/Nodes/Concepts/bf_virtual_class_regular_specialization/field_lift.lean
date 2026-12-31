module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.field_eval
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.common_base
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.field_refinement
import HodgeAtoms.Nodes.def.stack_layer.smooth_chart_str
public section

open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HomologicalComplex

open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

open scoped AlgebraicGeometry TensorProduct Classical

open HodgeAtoms.doubleExtRees

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A pair of marked field points lifts after extension to the same point of
a smooth overlap preserving both deformation parameters. -/
theorem regularSpecialization_fieldLift
    {K : Type} [Field K] {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (M₁ M₀ : StackFiniteLocallyFreeModule X.X) (δ : M₀.carrier ⟶ M₁.carrier)
    (P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution))
    (b₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₀) ≅ P.zero.dual)
    (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₁) ≅ P.neg.dual)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ) ≫ b₁.hom =
        b₀.hom ≫ (MonoidalClosed.pre P.differential).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.X.toSchPseudofunctor))))
    {Y' Y : StackOver (Spec (.of K))} {i : StackOver.Hom Y' Y}
    {D : StackDeformationSpace i} {t : StackOver.Hom B Y}
    (W V : SpecializationFrame D t p.left hB.1 M₁)
    (hw : IsConormalFrame hX.1 hB.1 E.presentation P.differential
      (P.iso.hom ≫ E.morphism) M₁ b₁ W.W W.w W.s)
    (hv : IsConormalFrame hX.1 hB.1 E.presentation P.differential
      (P.iso.hom ≫ E.morphism) M₁ b₁ V.W V.w V.s)
    (hj : IsClosedImmersion (StackOver.twoFibreProductFst t i).left)
    (k : Spec (.of (doubleExtRees W.A W.G)) ⟶ Spec (.of K)) [LocallyOfFiniteType k]
    {N : StackInGroupoids.{0}} (π : StackInGroupoids.Hom N X.X)
    (z : N.toSchPseudofunctor.CoGrothendieck)
    (u₁ : (map π).obj z ⟶ W.W.point) (u₂ : (map π).obj z ⟶ V.W.point)
    {F : Type} [Field F] (hz : Nonempty (z.base ≅ Spec (.of F)))
    (a : Spec (.of F) ⟶ Spec (.of (doubleExtRees W.A W.G ⧸ Ideal.span {u W.A W.G,v W.A W.G})))
    :
    letI : CommRing V.A.AssociatedGraded := inferInstanceAs (CommRing V.A.AssociatedGraded)
    letI : Algebra (MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)) V.A.AssociatedGraded := inferInstanceAs (Algebra (MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)) V.A.AssociatedGraded)
    letI : CommRing V.G.AssociatedGraded := inferInstanceAs (CommRing V.G.AssociatedGraded)
    letI : Algebra (MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)) V.G.AssociatedGraded := inferInstanceAs (Algebra (MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)) V.G.AssociatedGraded)
    ∀ (b₂ : Spec (.of F) ⟶ Spec (.of (V.A.AssociatedGraded ⊗[MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)]
      V.G.AssociatedGraded))),
    (∀ (L : Type) [Field L] (w : N.toSchPseudofunctor.CoGrothendieck) [IsAffine w.base],
      Nonempty (w.base ≅ Spec (.of L)) → ∀ f : w ⟶ z,
      ∃ (ν : Γ(w.base, ⊤) ≃+* L) (r : Spec (.of L) ⟶ Spec (.of F))
        (ρ : (doubleExtRees W.A W.G ⧸ Ideal.span {u W.A W.G,v W.A W.G}) →+* L)
        (z₂ : (V.A.AssociatedGraded ⊗[MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)] V.G.AssociatedGraded) →+* L)
        (m : M₁.carrier.val.obj (op ((map π).obj w)))
        (y : D.total.X.toSchPseudofunctor.CoGrothendieck)
        (θ : (map D.projection.left).obj y ⟶ (map t.left).obj ((map p.left).obj ((map π).obj w))),
        IsIso θ.base ∧ Spec.map (CommRingCat.ofHom ρ) = r ≫ a ∧
        Spec.map (CommRingCat.ofHom z₂) = r ≫ b₂ ∧
        letI : IsAffine ((map π).obj w).base := inferInstanceAs (IsAffine w.base)
        SpecializationFrameEvaluation W δ ((map π).map f ≫ u₁) m θ ν (ρ.comp (tensorToQuot W.A W.G).toRingHom) ∧
        SpecializationFrameEvaluation V δ ((map π).map f ≫ u₂) m θ ν z₂) →
    ∃ (Q : CommRingCat.{0}) (_ : IsDomain Q) (q : Spec Q ⟶ Spec (.of K)) (_ : LocallyOfFiniteType q)
      (j : CommRingCat.of (doubleExtRees W.A W.G) ⟶ Q) (j' : CommRingCat.of (doubleExtRees V.A V.G) ⟶ Q),
      Smooth (Spec.map j) ∧ Smooth (Spec.map j') ∧ j (u W.A W.G) = j' (u V.A V.G) ∧
      j (v W.A W.G) = j' (v V.A V.G) ∧
      ∃ (L : Type) (_ : Field L) (r : Spec (.of L) ⟶ Spec (.of F))
        (ρ : (doubleExtRees W.A W.G ⧸ Ideal.span {u W.A W.G,v W.A W.G}) →+* L)
        (z₂ : (V.A.AssociatedGraded ⊗[MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)] V.G.AssociatedGraded) →+* L),
        Spec.map (CommRingCat.ofHom ρ) = r ≫ a ∧ Spec.map (CommRingCat.ofHom z₂) = r ≫ b₂ ∧
        ∃ (w : Q →+* L) (s : (doubleExtRees V.A V.G ⧸ Ideal.span {u V.A V.G,v V.A V.G}) →+* L),
          w.comp j.hom = ρ.comp (Ideal.Quotient.mk _) ∧
          s.comp (Ideal.Quotient.mk _) = w.comp j'.hom ∧
          s.comp (tensorToQuot V.A V.G).toRingHom = z₂ := by
  let : CommRing V.A.AssociatedGraded := inferInstanceAs (CommRing V.A.AssociatedGraded)
  let : Algebra (MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)) V.A.AssociatedGraded := inferInstanceAs (Algebra (MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)) V.A.AssociatedGraded)
  let : CommRing V.G.AssociatedGraded := inferInstanceAs (CommRing V.G.AssociatedGraded)
  let : Algebra (MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)) V.G.AssociatedGraded := inferInstanceAs (Algebra (MvPolynomial (Fin V.q) Γ(V.W.P, ⊤)) V.G.AssociatedGraded)
  intro b₂ eval
  have := W.aff
  have := V.aff
  have := V.affU
  have := V.qc
  have := W.affT
  have := V.affT
  have := W.closed
  have := V.closed
  have := V.W.isClosedImmersion
  refine (regularSpecialization_fieldRefinement π hX.1 V.W W.W z u₂ u₁ hz).elim fun C h₁ =>
    h₁.elim fun hP h₂ => h₂.elim fun hU h₃ => h₃.elim fun β h₄ => h₄.elim fun α h₅ =>
    h₅.elim fun chart h₆ => h₆.elim fun het h₇ => h₇.elim fun er h₈ => h₈.elim fun es h₉ =>
    h₉.elim fun o refinePt => ?_
  have sm := smooth_str_of_smooth_chart B hB.1 hB.2.1 C.toTarget C.smooth
  refine (regularSpecialization_stabilizedLift α.ambient β.ambient hB.1 V.atlas V.Ω V.δ V.diff
    chart het er.some es.some (B.str ((C.toTarget.app ⟨op C.P⟩).toFunctor.obj ⟨⟨𝟙 C.P⟩⟩)) o).elim
    fun H d₁ => d₁.elim fun hH d₂ => d₂.elim fun hI d₃ => d₃.elim fun h data => ?_
  obtain ⟨M,centre⟩ := regularSpecialization_commonBase i t hj C h
  have ef := centre W.W α.ambient W.k W.cart W.r W.comparison
  have eg := centre V.W β.ambient V.k V.cart V.r V.comparison
  rw [W.centre] at ef
  rw [V.centre] at eg
  refine (data.2.2 W.I V.I M ef eg).elim fun φ d₄ => d₄.elim fun ψ d₅ => ?_
  have co := d₅.2.2.2.2
  refine (co.2.2 W.A W.G V.A V.G W.first W.second V.first V.second k).elim
    fun i₁ s₁ => s₁.elim fun i₂ s₂ => s₂.elim fun Q s₃ => s₃.elim fun hQ s₄ =>
    s₄.elim fun q s₅ => s₅.elim fun hq s₆ => s₆.elim fun j s₇ => s₇.elim fun j' st => ?_
  have smap := st.2.2
  refine ⟨Q,hQ,q,hq,j,j',smap.1,smap.2.1,smap.2.2.1,smap.2.2.2.1,?_⟩
  refine (refinePt h data.2.1).elim fun L l₁ => l₁.elim fun hL l₂ => l₂.elim fun w l₃ =>
    l₃.elim fun hw' l₄ => l₄.elim fun f l₅ => l₅.elim fun s l₆ => l₆.elim fun l hl => ?_
  have : IsAffine w.base := (IsAffine.iff_of_isIso hw'.some.hom).mpr inferInstance
  have : IsAffine ((map π).obj w).base := inferInstanceAs (IsAffine w.base)
  refine (eval L w hw' f).elim fun ν t₁ => t₁.elim fun r t₂ => t₂.elim fun ρ t₃ =>
    t₃.elim fun z₂ t₄ => t₄.elim fun m t₅ => t₅.elim fun y t₆ => t₆.elim fun θ ht => ?_
  have := ht.1
  refine ⟨L,hL,r,ρ,z₂,ht.2.1,ht.2.2.1,?_⟩
  have ew := ht.2.2.2.1
  have ev := ht.2.2.2.2
  rw [← hl.2.2] at ew
  rw [← hl.2.1] at ev
  have eqs := regularSpecialization_fieldEval hX hB p E M₁ M₀ δ P b₀ b₁ hb W V C α β hw hv
    ((map π).obj w) s h l hl.1 ν M ef eg φ ψ co.1 co.2.1 i₁ st.1 ρ z₂ m θ ew ev
  refine (smap.2.2.2.2 l s.base hl.1 ν.toRingHom (ρ.comp (Ideal.Quotient.mk _)) z₂
    eqs.1 eqs.2.1 eqs.2.2.1 eqs.2.2.2.1 eqs.2.2.2.2).elim fun χ hc => ?_
  exact hc.2.2.2.elim fun d hd => ⟨χ,d,hc.1,hd⟩
end HodgeAtoms.Stack
