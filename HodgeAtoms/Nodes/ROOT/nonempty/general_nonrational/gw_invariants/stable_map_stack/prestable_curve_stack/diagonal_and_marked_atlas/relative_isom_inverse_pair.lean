module

public import StacksFrontier.AlgebraicGeometry.Artin.ContractionSolutionCurveFamilyRelocalize
public import StacksFrontier.AlgebraicGeometry.Quot.ComplexesStackFiniteTypeReduction
public import StacksFrontier.AlgebraicGeometry.Quot.StackOfSpacesDiagonal
public import StacksFrontier.AlgebraicGeometry.Quot.IsomorphismLocusInRelativeMorphisms

import StacksFrontier.AlgebraicGeometry.Stacks.Criteria.RestrictionOfScalarsEtale
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

public noncomputable section
open CategoryTheory CategoryTheory.Limits Stacks.AlgebraicGeometry Opposite
namespace HodgeAtoms.Stack
universe u

/-- Over the terminal representable on the big fppf site, the presheaf of mutually inverse pairs between two algebraic spaces is isomorphic to the subfunctor of invertible relative morphisms. -/
theorem relativeIsomIsoSubfunctor
    {B : BigFppfSite.{u}} {T : _root_.AlgebraicGeometry.Scheme.{u}}
    {hT : B.Contains T}
    (F G : AlgebraicSpaces B T hT) :
    let Q := Over.mk (𝟙 (B.obj hT))
    let I := Space.relativeIsom B T hT F.obj G.obj (yoneda.obj Q)
      (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
      F.property G.property (isAlgebraicSpace_yoneda B T hT Q)
    let J₀ := Space.isomSubfunctor B T hT F.obj G.obj (yoneda.obj Q)
      (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
      F.property G.property (isAlgebraicSpace_yoneda B T hT Q)
    Nonempty (I ≅ J₀.toFunctor) := by
  intro Q I J₀
  have fwdIso : ∀ {Z X Qp Tp : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u}
      {z : Z ⟶ Qp} {x : X ⟶ Qp} {a : Tp ⟶ Qp}
      (p : Space.RelativeMorphism B T hT Z X Qp z x Tp)
      (q : Space.RelativeMorphism B T hT X Z Qp x z Tp)
      (hb : p.base = q.base)
      (h1 : Space.RelativeMorphism.comp p q hb =
        Space.RelativeMorphism.identity z a)
      (h2 : Space.RelativeMorphism.comp q p hb.symm =
        Space.RelativeMorphism.identity x a),
      p.IsRelativeIso := by
    intro Z X Qp Tp z x a p q hb h1 h2
    obtain ⟨pb, pm, pc⟩ := p
    obtain ⟨qb, qm, qc⟩ := q
    have hbase : pb = a := by
      have h := congrArg Space.RelativeMorphism.base h1
      simpa using h
    subst hbase
    obtain rfl : pb = qb := hb
    have hm1 : (Space.RelativeMorphism.comp ⟨pb, pm, pc⟩ ⟨pb, qm, qc⟩
        rfl).morphism = pullback.snd pb z := by
      have h := h1
      simp only [Space.RelativeMorphism.comp, Space.RelativeMorphism.identity,
        Space.RelativeMorphism.mk.injEq] at h
      exact eq_of_heq h.2
    have hm2 : (Space.RelativeMorphism.comp ⟨pb, qm, qc⟩ ⟨pb, pm, pc⟩
        rfl).morphism = pullback.snd pb x := by
      have h := h2
      simp only [Space.RelativeMorphism.comp, Space.RelativeMorphism.identity,
        Space.RelativeMorphism.mk.injEq] at h
      exact eq_of_heq h.2
    have hcomp1 : (Space.RelativeMorphism.comp ⟨pb, pm, pc⟩ ⟨pb, qm, qc⟩
        rfl).morphism =
        (⟨pb, pm, pc⟩ : Space.RelativeMorphism B T hT Z X Qp z x Tp).baseChangeMap ≫
          qm := rfl
    have hcomp2 : (Space.RelativeMorphism.comp ⟨pb, qm, qc⟩ ⟨pb, pm, pc⟩
        rfl).morphism =
        (⟨pb, qm, qc⟩ : Space.RelativeMorphism B T hT X Z Qp x z Tp).baseChangeMap ≫
          pm := rfl
    have hf : (⟨pb, pm, pc⟩ :
        Space.RelativeMorphism B T hT Z X Qp z x Tp).baseChangeMap ≫
        (⟨pb, qm, qc⟩ :
          Space.RelativeMorphism B T hT X Z Qp x z Tp).baseChangeMap =
        𝟙 (pullback pb z) := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Space.RelativeMorphism.baseChangeMap_comp_fst,
          Space.RelativeMorphism.baseChangeMap_comp_fst, Category.id_comp]
      · rw [Category.assoc, Space.RelativeMorphism.baseChangeMap_comp_snd,
          Category.id_comp, ← hcomp1]
        exact hm1
    have hinv : (⟨pb, qm, qc⟩ :
        Space.RelativeMorphism B T hT X Z Qp x z Tp).baseChangeMap ≫
        (⟨pb, pm, pc⟩ :
          Space.RelativeMorphism B T hT Z X Qp z x Tp).baseChangeMap =
        𝟙 (pullback pb x) := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Space.RelativeMorphism.baseChangeMap_comp_fst,
          Space.RelativeMorphism.baseChangeMap_comp_fst, Category.id_comp]
      · rw [Category.assoc, Space.RelativeMorphism.baseChangeMap_comp_snd,
          Category.id_comp, ← hcomp2]
        exact hm2
    exact ⟨⟨_, hf, hinv⟩⟩
  have bwdEq : ∀ {Z X Qp Tp : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u}
      {z : Z ⟶ Qp} {x : X ⟶ Qp} {a : Tp ⟶ Qp}
      (p : Space.RelativeMorphism B T hT Z X Qp z x Tp)
      (q : Space.RelativeMorphism B T hT X Z Qp x z Tp)
      (q' : Space.RelativeMorphism B T hT X Z Qp x z Tp)
      (hb : p.base = q.base)
      (h1 : Space.RelativeMorphism.comp p q hb =
        Space.RelativeMorphism.identity z a)
      (h2 : Space.RelativeMorphism.comp q p hb.symm =
        Space.RelativeMorphism.identity x a)
      (hq'base : q'.base = p.base)
      (g : pullback p.base x ⟶ pullback p.base z)
      (hg : p.baseChangeMap ≫ g = 𝟙 _)
      (hg' : g ≫ p.baseChangeMap = 𝟙 _)
      (hm : (pullback.congrHom hq'base.symm (rfl : x = x)).hom ≫
          q'.morphism = g ≫ pullback.snd p.base z),
      q' = q := by
    intro Z X Qp Tp z x a p q q' hb h1 h2 hq'base g hg hg' hm
    obtain ⟨pb, pm, pc⟩ := p
    obtain ⟨qb, qm, qc⟩ := q
    obtain ⟨q'b, q'm, q'c⟩ := q'
    have hbase : pb = a := by
      have h := congrArg Space.RelativeMorphism.base h1
      simpa using h
    subst hbase
    obtain rfl : pb = qb := hb
    obtain rfl : pb = q'b := hq'base.symm
    simp only [_root_.Stacks.CategoryTheory.Limits.pullback.congrHom_rfl,
      Category.id_comp] at hm
    have hm1 : (Space.RelativeMorphism.comp ⟨pb, pm, pc⟩ ⟨pb, qm, qc⟩
        rfl).morphism = pullback.snd pb z := by
      have h := h1
      simp only [Space.RelativeMorphism.comp, Space.RelativeMorphism.identity,
        Space.RelativeMorphism.mk.injEq] at h
      exact eq_of_heq h.2
    have hcomp1 : (Space.RelativeMorphism.comp ⟨pb, pm, pc⟩ ⟨pb, qm, qc⟩
        rfl).morphism =
        (⟨pb, pm, pc⟩ : Space.RelativeMorphism B T hT Z X Qp z x Tp).baseChangeMap ≫
          qm := rfl
    have hfq : (⟨pb, pm, pc⟩ :
        Space.RelativeMorphism B T hT Z X Qp z x Tp).baseChangeMap ≫ qm =
        pullback.snd pb z := by
      rw [← hcomp1]
      exact hm1
    refine Space.RelativeMorphism.ext_of_base_eq rfl ?_
    simp only [_root_.Stacks.CategoryTheory.Limits.pullback.congrHom_rfl,
      Category.id_comp]
    calc q'm = g ≫ pullback.snd pb z := hm
      _ = g ≫ (⟨pb, pm, pc⟩ :
            Space.RelativeMorphism B T hT Z X Qp z x Tp).baseChangeMap ≫ qm := by
          rw [hfq]
      _ = qm := by rw [← Category.assoc, hg', Category.id_comp]
  have compId : ∀ {Z X Qp Tp : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u}
      {z : Z ⟶ Qp} {x : X ⟶ Qp}
      (p : Space.RelativeMorphism B T hT Z X Qp z x Tp)
      (q : Space.RelativeMorphism B T hT X Z Qp x z Tp)
      (hqbase : q.base = p.base)
      (g : pullback p.base x ⟶ pullback p.base z)
      (hg : p.baseChangeMap ≫ g = 𝟙 _)
      (hg' : g ≫ p.baseChangeMap = 𝟙 _)
      (hm : (pullback.congrHom hqbase.symm (rfl : x = x)).hom ≫
          q.morphism = g ≫ pullback.snd p.base z),
      Space.RelativeMorphism.comp p q hqbase.symm =
        Space.RelativeMorphism.identity z p.base ∧
      Space.RelativeMorphism.comp q p hqbase =
        Space.RelativeMorphism.identity x p.base := by
    intro Z X Qp Tp z x p q hqbase g hg hg' hm
    obtain ⟨pb, pm, pc⟩ := p
    obtain ⟨qb, qm, qc⟩ := q
    obtain rfl : pb = qb := hqbase.symm
    simp only [_root_.Stacks.CategoryTheory.Limits.pullback.congrHom_rfl,
      Category.id_comp] at hm
    have hcomp1 : (Space.RelativeMorphism.comp ⟨pb, pm, pc⟩ ⟨pb, qm, qc⟩
        rfl).morphism =
        (⟨pb, pm, pc⟩ : Space.RelativeMorphism B T hT Z X Qp z x Tp).baseChangeMap ≫
          qm := rfl
    have hcomp2 : (Space.RelativeMorphism.comp ⟨pb, qm, qc⟩ ⟨pb, pm, pc⟩
        rfl).morphism =
        (⟨pb, qm, qc⟩ : Space.RelativeMorphism B T hT X Z Qp x z Tp).baseChangeMap ≫
          pm := rfl
    have hqf : (⟨pb, qm, qc⟩ :
        Space.RelativeMorphism B T hT X Z Qp x z Tp).baseChangeMap = g := by
      refine pullback.hom_ext ?_ ?_
      · calc (⟨pb, qm, qc⟩ :
              Space.RelativeMorphism B T hT X Z Qp x z Tp).baseChangeMap ≫
              pullback.fst pb z = pullback.fst pb x :=
            Space.RelativeMorphism.baseChangeMap_comp_fst
              (⟨pb, qm, qc⟩ : Space.RelativeMorphism B T hT X Z Qp x z Tp)
          _ = g ≫ pullback.fst pb z := by
            rw [show pullback.fst pb z =
                (⟨pb, pm, pc⟩ :
                  Space.RelativeMorphism B T hT Z X Qp z x Tp).baseChangeMap ≫
                  pullback.fst pb x from
                (Space.RelativeMorphism.baseChangeMap_comp_fst
                  (⟨pb, pm, pc⟩ :
                    Space.RelativeMorphism B T hT Z X Qp z x Tp)).symm,
              ← Category.assoc, hg', Category.id_comp]
      · rw [Space.RelativeMorphism.baseChangeMap_comp_snd]
        exact hm
    constructor
    · refine Space.RelativeMorphism.ext_of_base_eq rfl ?_
      refine Eq.trans hcomp1 (Eq.trans (congrArg (fun t => (⟨pb, pm, pc⟩ :
        Space.RelativeMorphism B T hT Z X Qp z x Tp).baseChangeMap ≫ t) hm) ?_)
      rw [← Category.assoc, hg, Category.id_comp]
      show pullback.snd pb z =
        (pullback.congrHom (rfl : pb = pb) (rfl : z = z)).hom ≫
          (Space.RelativeMorphism.identity z pb).morphism
      rw [_root_.Stacks.CategoryTheory.Limits.pullback.congrHom_rfl pb z]
      exact (Category.id_comp _).symm
    · refine Space.RelativeMorphism.ext_of_base_eq rfl ?_
      refine Eq.trans hcomp2 (Eq.trans (congrArg (fun t => t ≫ pm) hqf)
        (Eq.trans (congrArg (fun t => g ≫ t)
          (Space.RelativeMorphism.baseChangeMap_comp_snd
            (⟨pb, pm, pc⟩ :
              Space.RelativeMorphism B T hT Z X Qp z x Tp)).symm) ?_))
      rw [← Category.assoc, hg', Category.id_comp]
      show pullback.snd pb x =
        (pullback.congrHom (rfl : pb = pb) (rfl : x = x)).hom ≫
          (Space.RelativeMorphism.identity x pb).morphism
      rw [_root_.Stacks.CategoryTheory.Limits.pullback.congrHom_rfl pb x]
      exact (Category.id_comp _).symm
  have isomExt : ∀ (U : BigFppfOver B T hT) {s₁ s₂ : I.obj (op U)},
      Space.relativeIsomForward B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U s₁ =
        Space.relativeIsomForward B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U s₂ →
      Space.relativeIsomBackward B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U s₁ =
        Space.relativeIsomBackward B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U s₂ →
      s₁ = s₂ := by
    intro U s₁ s₂ hfwd hbwd
    have typesExt : ∀ {A1 B1 C1 D1 : Type u} {p1 : A1 ⟶ B1} {p2 : A1 ⟶ C1}
        {f1 : B1 ⟶ D1} {g1 : C1 ⟶ D1},
        IsPullback p1 p2 f1 g1 → ∀ {x' y' : A1}, p1 x' = p1 y' →
          p2 x' = p2 y' → x' = y' := by
      intro A1 B1 C1 D1 p1 p2 f1 g1 h x' y' h1 h2
      have hhom : (↾fun _ : PUnit.{u + 1} => x') =
          (↾fun _ : PUnit.{u + 1} => y') :=
        Limits.PullbackCone.IsLimit.hom_ext h.isLimit
          (by ext _; exact h1) (by ext _; exact h2)
      exact congrArg (fun k : PUnit.{u + 1} ⟶ A1 => k PUnit.unit) hhom
    have hPBI := (IsPullback.of_hasPullback
      (Space.relativeHomCompPair B T hT F.obj G.obj (yoneda.obj Q)
        (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
        F.property G.property (isAlgebraicSpace_yoneda B T hT Q))
      (Space.relativeHomIdentityPair B T hT F.obj G.obj (yoneda.obj Q)
        (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
        F.property G.property (isAlgebraicSpace_yoneda B T hT Q))).map
      ((evaluation _ _).obj (op U))
    have hPBP := (IsPullback.of_hasPullback
      (Space.relativeHomProjection B T hT F.obj G.obj (yoneda.obj Q)
        (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
        F.property G.property (isAlgebraicSpace_yoneda B T hT Q))
      (Space.relativeHomProjection B T hT G.obj F.obj (yoneda.obj Q)
        (Space.toYonedaId B T hT G.obj) (Space.toYonedaId B T hT F.obj)
        G.property F.property (isAlgebraicSpace_yoneda B T hT Q))).map
      ((evaluation _ _).obj (op U))
    refine typesExt hPBI ?_ ?_
    · refine typesExt hPBP ?_ ?_
      · exact (Space.relativeHomSections B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U).injective hfwd
      · exact (Space.relativeHomSections B T hT G.obj F.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT G.obj) (Space.toYonedaId B T hT F.obj)
          G.property F.property (isAlgebraicSpace_yoneda B T hT Q) U).injective hbwd
    · exact (Over.mkIdTerminal (X := B.obj hT)).hom_ext _ _
  have mkIsom : ∀ (U : BigFppfOver B T hT)
      (p : Space.RelativeMorphism B T hT F.obj G.obj (yoneda.obj Q)
        (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
        (yoneda.obj U))
      (q : Space.RelativeMorphism B T hT G.obj F.obj (yoneda.obj Q)
        (Space.toYonedaId B T hT G.obj) (Space.toYonedaId B T hT F.obj)
        (yoneda.obj U))
      (hb : p.base = q.base),
      Space.RelativeMorphism.comp p q hb =
          Space.RelativeMorphism.identity (Space.toYonedaId B T hT F.obj)
            p.base →
      Space.RelativeMorphism.comp q p hb.symm =
          Space.RelativeMorphism.identity (Space.toYonedaId B T hT G.obj)
            p.base →
      ∃ s : I.obj (op U),
        Space.relativeIsomForward B T hT F.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U s = p ∧
        Space.relativeIsomBackward B T hT F.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U s = q := by
    intro U p q hb hcomp1 hcomp2
    have hterm : IsTerminal (yoneda.obj Q) :=
      (Over.mkIdTerminal (X := B.obj hT)).isTerminalObj yoneda _
    have typesExt : ∀ {A1 B1 C1 D1 : Type u} {p1 : A1 ⟶ B1} {p2 : A1 ⟶ C1}
        {f1 : B1 ⟶ D1} {g1 : C1 ⟶ D1},
        IsPullback p1 p2 f1 g1 → ∀ {x' y' : A1}, p1 x' = p1 y' →
          p2 x' = p2 y' → x' = y' := by
      intro A1 B1 C1 D1 p1 p2 f1 g1 h x' y' h1 h2
      have hhom : (↾fun _ : PUnit.{u + 1} => x') =
          (↾fun _ : PUnit.{u + 1} => y') :=
        Limits.PullbackCone.IsLimit.hom_ext h.isLimit
          (by ext _; exact h1) (by ext _; exact h2)
      exact congrArg (fun k : PUnit.{u + 1} ⟶ A1 => k PUnit.unit) hhom
    let m12 := (Space.relativeHomSections B T hT F.obj G.obj (yoneda.obj Q)
      (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
      F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U).symm p
    let m21 := (Space.relativeHomSections B T hT G.obj F.obj (yoneda.obj Q)
      (Space.toYonedaId B T hT G.obj) (Space.toYonedaId B T hT F.obj)
      G.property F.property (isAlgebraicSpace_yoneda B T hT Q) U).symm q
    let pairPt : (Space.relativeHomPair B T hT F.obj G.obj (yoneda.obj Q)
        (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
        F.property G.property (isAlgebraicSpace_yoneda B T hT Q)).obj (op U) :=
      yonedaEquiv (pullback.lift (yonedaEquiv.symm m12) (yonedaEquiv.symm m21)
        (hterm.hom_ext _ _))
    have hpair1 : (pullback.fst
        (Space.relativeHomProjection B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q))
        (Space.relativeHomProjection B T hT G.obj F.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT G.obj) (Space.toYonedaId B T hT F.obj)
          G.property F.property
          (isAlgebraicSpace_yoneda B T hT Q))).app (op U) pairPt = m12 := by
      have h := congrArg yonedaEquiv (pullback.lift_fst
        (f := Space.relativeHomProjection B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q))
        (g := Space.relativeHomProjection B T hT G.obj F.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT G.obj) (Space.toYonedaId B T hT F.obj)
          G.property F.property (isAlgebraicSpace_yoneda B T hT Q))
        (yonedaEquiv.symm m12) (yonedaEquiv.symm m21) (hterm.hom_ext _ _))
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply] at h
      exact h
    have hpair2 : (pullback.snd
        (Space.relativeHomProjection B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q))
        (Space.relativeHomProjection B T hT G.obj F.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT G.obj) (Space.toYonedaId B T hT F.obj)
          G.property F.property
          (isAlgebraicSpace_yoneda B T hT Q))).app (op U) pairPt = m21 := by
      have h := congrArg yonedaEquiv (pullback.lift_snd
        (f := Space.relativeHomProjection B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q))
        (g := Space.relativeHomProjection B T hT G.obj F.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT G.obj) (Space.toYonedaId B T hT F.obj)
          G.property F.property (isAlgebraicSpace_yoneda B T hT Q))
        (yonedaEquiv.symm m12) (yonedaEquiv.symm m21) (hterm.hom_ext _ _))
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply] at h
      exact h
    have hfwd_eq : Space.relativeHomPairFst B T hT F.obj G.obj (yoneda.obj Q)
        (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
        F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U pairPt = p :=
      (congrArg (Space.relativeHomSections B T hT F.obj G.obj (yoneda.obj Q)
        (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
        F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U) hpair1).trans
        (Equiv.apply_symm_apply _ _)
    have hbwd_eq : Space.relativeHomPairSnd B T hT F.obj G.obj (yoneda.obj Q)
        (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
        F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U pairPt = q :=
      (congrArg (Space.relativeHomSections B T hT G.obj F.obj (yoneda.obj Q)
        (Space.toYonedaId B T hT G.obj) (Space.toYonedaId B T hT F.obj)
        G.property F.property (isAlgebraicSpace_yoneda B T hT Q) U) hpair2).trans
        (Equiv.apply_symm_apply _ _)
    have hcomp_id : (Space.relativeHomCompPair B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q)).app (op U)
          pairPt =
        (Space.relativeHomIdentityPair B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q)).app (op U)
          (Over.homMk U.hom (by simp [Q])) := by
      have hPBEnd := (IsPullback.of_hasPullback
        (Space.relativeHomProjection B T hT F.obj F.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT F.obj)
          F.property F.property (isAlgebraicSpace_yoneda B T hT Q))
        (Space.relativeHomProjection B T hT G.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT G.obj) (Space.toYonedaId B T hT G.obj)
          G.property G.property (isAlgebraicSpace_yoneda B T hT Q))).map
        ((evaluation _ _).obj (op U))
      refine typesExt hPBEnd ?_ ?_
      · have hL_mor : Space.relativeHomCompPair B T hT F.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) ≫
            pullback.fst
              (Space.relativeHomProjection B T hT F.obj F.obj (yoneda.obj Q)
                (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT F.obj)
                F.property F.property (isAlgebraicSpace_yoneda B T hT Q))
              (Space.relativeHomProjection B T hT G.obj G.obj (yoneda.obj Q)
                (Space.toYonedaId B T hT G.obj) (Space.toYonedaId B T hT G.obj)
                G.property G.property (isAlgebraicSpace_yoneda B T hT Q)) =
          Space.relativeHomCompFst B T hT F.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) :=
          pullback.lift_fst _ _ _
        have hR_mor : Space.relativeHomIdentityPair B T hT F.obj G.obj
            (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) ≫
            pullback.fst
              (Space.relativeHomProjection B T hT F.obj F.obj (yoneda.obj Q)
                (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT F.obj)
                F.property F.property (isAlgebraicSpace_yoneda B T hT Q))
              (Space.relativeHomProjection B T hT G.obj G.obj (yoneda.obj Q)
                (Space.toYonedaId B T hT G.obj) (Space.toYonedaId B T hT G.obj)
                G.property G.property (isAlgebraicSpace_yoneda B T hT Q)) =
          Space.relativeHomIdentitySection B T hT F.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) F.property
            (isAlgebraicSpace_yoneda B T hT Q) :=
          pullback.lift_fst _ _ _
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hL_mor (op U))
          pairPt).trans
          (Eq.trans ?_ (ConcreteCategory.congr_hom
            (NatTrans.congr_app hR_mor (op U))
            (Over.homMk U.hom (by simp [Q]))).symm)
        apply (Space.relativeHomSections B T hT F.obj F.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT F.obj)
          F.property F.property (isAlgebraicSpace_yoneda B T hT Q) U).injective
        have hL_sec : Space.relativeHomSections B T hT F.obj F.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT F.obj)
            F.property F.property (isAlgebraicSpace_yoneda B T hT Q) U
            ((Space.relativeHomCompFst B T hT F.obj G.obj (yoneda.obj Q)
              (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
              F.property G.property
              (isAlgebraicSpace_yoneda B T hT Q)).app (op U) pairPt) =
            Space.RelativeMorphism.comp
              (Space.relativeHomPairFst B T hT F.obj G.obj (yoneda.obj Q)
                (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
                F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U pairPt)
              (Space.relativeHomPairSnd B T hT F.obj G.obj (yoneda.obj Q)
                (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
                F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U pairPt)
              (Space.relativeHomPair_base_eq B T hT F.obj G.obj (yoneda.obj Q)
                (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
                F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U pairPt) :=
          Equiv.apply_symm_apply _ _
        have hR_sec : Space.relativeHomSections B T hT F.obj F.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT F.obj)
            F.property F.property (isAlgebraicSpace_yoneda B T hT Q) U
            ((Space.relativeHomIdentitySection B T hT F.obj (yoneda.obj Q)
              (Space.toYonedaId B T hT F.obj) F.property
              (isAlgebraicSpace_yoneda B T hT Q)).app (op U)
              (Over.homMk U.hom (by simp [Q]))) =
            Space.RelativeMorphism.identity (Space.toYonedaId B T hT F.obj)
              (yonedaEquiv.symm (Over.homMk U.hom (by simp [Q]) :
                (yoneda.obj Q).obj (op U))) :=
          Space.sections_relativeHomIdentity
            (Space.relativeHomData B T hT F.obj F.obj (yoneda.obj Q)
              (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT F.obj)
              F.property F.property (isAlgebraicSpace_yoneda B T hT Q)) (op U) _
        rw [hL_sec, hR_sec]
        have hstep : ∀ (a : Space.RelativeMorphism B T hT F.obj G.obj
              (yoneda.obj Q) (Space.toYonedaId B T hT F.obj)
              (Space.toYonedaId B T hT G.obj) (yoneda.obj U))
            (b : Space.RelativeMorphism B T hT G.obj F.obj (yoneda.obj Q)
              (Space.toYonedaId B T hT G.obj) (Space.toYonedaId B T hT F.obj)
              (yoneda.obj U)) (hab : a.base = b.base),
            a = p → b = q →
            Space.RelativeMorphism.comp a b hab =
              Space.RelativeMorphism.comp p q hb := by
          rintro a b hab rfl rfl
          rfl
        rw [hstep _ _ _ hfwd_eq hbwd_eq]
        have hbase_id : yonedaEquiv.symm (Over.homMk U.hom (by simp [Q]) :
            (yoneda.obj Q).obj (op U)) = p.base := hterm.hom_ext _ _
        rw [hbase_id]
        exact hcomp1
      · have hL_mor : Space.relativeHomCompPair B T hT F.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) ≫
            pullback.snd
              (Space.relativeHomProjection B T hT F.obj F.obj (yoneda.obj Q)
                (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT F.obj)
                F.property F.property (isAlgebraicSpace_yoneda B T hT Q))
              (Space.relativeHomProjection B T hT G.obj G.obj (yoneda.obj Q)
                (Space.toYonedaId B T hT G.obj) (Space.toYonedaId B T hT G.obj)
                G.property G.property (isAlgebraicSpace_yoneda B T hT Q)) =
          Space.relativeHomCompSnd B T hT F.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) :=
          pullback.lift_snd _ _ _
        have hR_mor : Space.relativeHomIdentityPair B T hT F.obj G.obj
            (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) ≫
            pullback.snd
              (Space.relativeHomProjection B T hT F.obj F.obj (yoneda.obj Q)
                (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT F.obj)
                F.property F.property (isAlgebraicSpace_yoneda B T hT Q))
              (Space.relativeHomProjection B T hT G.obj G.obj (yoneda.obj Q)
                (Space.toYonedaId B T hT G.obj) (Space.toYonedaId B T hT G.obj)
                G.property G.property (isAlgebraicSpace_yoneda B T hT Q)) =
          Space.relativeHomIdentitySection B T hT G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT G.obj) G.property
            (isAlgebraicSpace_yoneda B T hT Q) :=
          pullback.lift_snd _ _ _
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hL_mor (op U))
          pairPt).trans
          (Eq.trans ?_ (ConcreteCategory.congr_hom
            (NatTrans.congr_app hR_mor (op U))
            (Over.homMk U.hom (by simp [Q]))).symm)
        apply (Space.relativeHomSections B T hT G.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT G.obj) (Space.toYonedaId B T hT G.obj)
          G.property G.property (isAlgebraicSpace_yoneda B T hT Q) U).injective
        have hL_sec : Space.relativeHomSections B T hT G.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT G.obj) (Space.toYonedaId B T hT G.obj)
            G.property G.property (isAlgebraicSpace_yoneda B T hT Q) U
            ((Space.relativeHomCompSnd B T hT F.obj G.obj (yoneda.obj Q)
              (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
              F.property G.property
              (isAlgebraicSpace_yoneda B T hT Q)).app (op U) pairPt) =
            Space.RelativeMorphism.comp
              (Space.relativeHomPairSnd B T hT F.obj G.obj (yoneda.obj Q)
                (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
                F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U pairPt)
              (Space.relativeHomPairFst B T hT F.obj G.obj (yoneda.obj Q)
                (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
                F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U pairPt)
              (Space.relativeHomPair_base_eq B T hT F.obj G.obj (yoneda.obj Q)
                (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
                F.property G.property
                (isAlgebraicSpace_yoneda B T hT Q) U pairPt).symm :=
          Equiv.apply_symm_apply _ _
        have hR_sec : Space.relativeHomSections B T hT G.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT G.obj) (Space.toYonedaId B T hT G.obj)
            G.property G.property (isAlgebraicSpace_yoneda B T hT Q) U
            ((Space.relativeHomIdentitySection B T hT G.obj (yoneda.obj Q)
              (Space.toYonedaId B T hT G.obj) G.property
              (isAlgebraicSpace_yoneda B T hT Q)).app (op U)
              (Over.homMk U.hom (by simp [Q]))) =
            Space.RelativeMorphism.identity (Space.toYonedaId B T hT G.obj)
              (yonedaEquiv.symm (Over.homMk U.hom (by simp [Q]) :
                (yoneda.obj Q).obj (op U))) :=
          Space.sections_relativeHomIdentity
            (Space.relativeHomData B T hT G.obj G.obj (yoneda.obj Q)
              (Space.toYonedaId B T hT G.obj) (Space.toYonedaId B T hT G.obj)
              G.property G.property (isAlgebraicSpace_yoneda B T hT Q)) (op U) _
        rw [hL_sec, hR_sec]
        have hstep : ∀ (a : Space.RelativeMorphism B T hT G.obj F.obj
              (yoneda.obj Q) (Space.toYonedaId B T hT G.obj)
              (Space.toYonedaId B T hT F.obj) (yoneda.obj U))
            (b : Space.RelativeMorphism B T hT F.obj G.obj (yoneda.obj Q)
              (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
              (yoneda.obj U)) (hab : a.base = b.base),
            a = q → b = p →
            Space.RelativeMorphism.comp a b hab =
              Space.RelativeMorphism.comp q p hb.symm := by
          rintro a b hab rfl rfl
          rfl
        rw [hstep _ _ _ hbwd_eq hfwd_eq]
        have hbase_id : yonedaEquiv.symm (Over.homMk U.hom (by simp [Q]) :
            (yoneda.obj Q).obj (op U)) = p.base := hterm.hom_ext _ _
        rw [hbase_id]
        exact hcomp2
    let s : I.obj (op U) := yonedaEquiv
      (pullback.lift (yonedaEquiv.symm pairPt) (hterm.from (yoneda.obj U)) (by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_comp]
        convert hcomp_id using 2
        exact (Over.mkIdTerminal (X := B.obj hT)).hom_ext _ _))
    have hpair_s : Space.relativeIsomPair B T hT F.obj G.obj (yoneda.obj Q)
        (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
        F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U s = pairPt :=
      (yonedaEquiv_comp _ _).symm.trans
        ((congrArg yonedaEquiv (pullback.lift_fst
          (f := Space.relativeHomCompPair B T hT F.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q))
          (g := Space.relativeHomIdentityPair B T hT F.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q))
          (yonedaEquiv.symm pairPt) (hterm.from (yoneda.obj U)) (by
            apply yonedaEquiv.injective
            rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_comp]
            convert hcomp_id using 2
            exact (Over.mkIdTerminal (X := B.obj hT)).hom_ext _ _))).trans
          (Equiv.apply_symm_apply _ _))
    refine ⟨s, ?_, ?_⟩
    · show Space.relativeHomPairFst B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U
          (Space.relativeIsomPair B T hT F.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U s) = p
      rw [hpair_s]
      exact hfwd_eq
    · show Space.relativeHomPairSnd B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U
          (Space.relativeIsomPair B T hT F.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U s) = q
      rw [hpair_s]
      exact hbwd_eq
  have mapFwdBwd : ∀ {U U' : BigFppfOver B T hT} (g : U' ⟶ U)
      (s : I.obj (op U)),
      Space.relativeIsomForward B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U'
          (I.map g.op s) =
        Space.RelativeMorphism.restrict (yoneda.map g)
          (Space.relativeIsomForward B T hT F.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U s) ∧
      Space.relativeIsomBackward B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U'
          (I.map g.op s) =
        Space.RelativeMorphism.restrict (yoneda.map g)
          (Space.relativeIsomBackward B T hT F.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U s) := by
    intro U U' g s
    constructor
    · have hpairmap : Space.relativeIsomPair B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U'
          (I.map g.op s) =
        (Space.relativeHomPair B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q)).map g.op
          (Space.relativeIsomPair B T hT F.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U s) :=
        NatTrans.naturality_apply
          (pullback.fst
            (Space.relativeHomCompPair B T hT F.obj G.obj (yoneda.obj Q)
              (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
              F.property G.property (isAlgebraicSpace_yoneda B T hT Q))
            (Space.relativeHomIdentityPair B T hT F.obj G.obj (yoneda.obj Q)
              (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
              F.property G.property (isAlgebraicSpace_yoneda B T hT Q))) g.op s
      show Space.relativeHomPairFst B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U'
          (Space.relativeIsomPair B T hT F.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U'
            (I.map g.op s)) = _
      rw [hpairmap]
      exact Space.relativeHomPairFst_map B T hT F.obj G.obj (yoneda.obj Q)
        (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
        F.property G.property (isAlgebraicSpace_yoneda B T hT Q) g _
    · have hpairmap : Space.relativeIsomPair B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U'
          (I.map g.op s) =
        (Space.relativeHomPair B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q)).map g.op
          (Space.relativeIsomPair B T hT F.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U s) :=
        NatTrans.naturality_apply
          (pullback.fst
            (Space.relativeHomCompPair B T hT F.obj G.obj (yoneda.obj Q)
              (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
              F.property G.property (isAlgebraicSpace_yoneda B T hT Q))
            (Space.relativeHomIdentityPair B T hT F.obj G.obj (yoneda.obj Q)
              (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
              F.property G.property (isAlgebraicSpace_yoneda B T hT Q))) g.op s
      show Space.relativeHomPairSnd B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U'
          (Space.relativeIsomPair B T hT F.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U'
            (I.map g.op s)) = _
      rw [hpairmap]
      exact Space.relativeHomPairSnd_map B T hT F.obj G.obj (yoneda.obj Q)
        (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
        F.property G.property (isAlgebraicSpace_yoneda B T hT Q) g _
  have mkOfIso : ∀ (U : BigFppfOver B T hT)
      (p : Space.RelativeMorphism B T hT F.obj G.obj (yoneda.obj Q)
        (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
        (yoneda.obj U))
      (hp : p.IsRelativeIso),
      ∃ s : I.obj (op U),
        Space.relativeIsomForward B T hT F.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U s = p ∧
        ∃ g : pullback p.base (Space.toYonedaId B T hT G.obj) ⟶
            pullback p.base (Space.toYonedaId B T hT F.obj),
          p.baseChangeMap ≫ g = 𝟙 _ ∧ g ≫ p.baseChangeMap = 𝟙 _ ∧
          ∃ q' : Space.RelativeMorphism B T hT G.obj F.obj (yoneda.obj Q)
              (Space.toYonedaId B T hT G.obj) (Space.toYonedaId B T hT F.obj)
              (yoneda.obj U),
            Space.relativeIsomBackward B T hT F.obj G.obj (yoneda.obj Q)
                (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
                F.property G.property (isAlgebraicSpace_yoneda B T hT Q)
                U s = q' ∧ q'.base = p.base ∧
            ∀ h : q'.base = p.base,
              (pullback.congrHom h.symm
                (rfl : Space.toYonedaId B T hT G.obj =
                  Space.toYonedaId B T hT G.obj)).hom ≫ q'.morphism =
                g ≫ pullback.snd p.base (Space.toYonedaId B T hT F.obj) := by
    intro U p hp
    haveI : IsIso p.baseChangeMap := hp
    let q' : Space.RelativeMorphism B T hT G.obj F.obj (yoneda.obj Q)
        (Space.toYonedaId B T hT G.obj) (Space.toYonedaId B T hT F.obj)
        (yoneda.obj U) :=
      { base := p.base
        morphism := inv p.baseChangeMap ≫
          pullback.snd p.base (Space.toYonedaId B T hT F.obj)
        commutes := by
          have key : inv p.baseChangeMap ≫
              pullback.fst p.base (Space.toYonedaId B T hT F.obj) =
              pullback.fst p.base (Space.toYonedaId B T hT G.obj) := by
            rw [show pullback.fst p.base (Space.toYonedaId B T hT F.obj) =
                p.baseChangeMap ≫
                  pullback.fst p.base (Space.toYonedaId B T hT G.obj) from
                (Space.RelativeMorphism.baseChangeMap_comp_fst p).symm,
              ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
          calc (inv p.baseChangeMap ≫
                pullback.snd p.base (Space.toYonedaId B T hT F.obj)) ≫
                Space.toYonedaId B T hT F.obj =
              inv p.baseChangeMap ≫
                (pullback.fst p.base (Space.toYonedaId B T hT F.obj) ≫
                  p.base) := by
                rw [Category.assoc, ← pullback.condition]
            _ = pullback.fst p.base (Space.toYonedaId B T hT G.obj) ≫
                p.base := by
                rw [← Category.assoc, key]
            _ = pullback.snd p.base (Space.toYonedaId B T hT G.obj) ≫
                Space.toYonedaId B T hT G.obj := pullback.condition }
    have hg : p.baseChangeMap ≫ inv p.baseChangeMap = 𝟙 _ :=
      IsIso.hom_inv_id _
    have hg' : inv p.baseChangeMap ≫ p.baseChangeMap = 𝟙 _ :=
      IsIso.inv_hom_id _
    have hm : (pullback.congrHom (rfl : p.base = q'.base)
        (rfl : Space.toYonedaId B T hT G.obj =
          Space.toYonedaId B T hT G.obj)).hom ≫ q'.morphism =
        inv p.baseChangeMap ≫
          pullback.snd p.base (Space.toYonedaId B T hT F.obj) := by
      rw [_root_.Stacks.CategoryTheory.Limits.pullback.congrHom_rfl p.base
        (Space.toYonedaId B T hT G.obj), Category.id_comp]
    have hcomp := compId p q' rfl (inv p.baseChangeMap) hg hg' hm
    obtain ⟨s, hs_fwd, hs_bwd⟩ := mkIsom U p q' rfl hcomp.1 hcomp.2
    refine ⟨s, hs_fwd, inv p.baseChangeMap, hg, hg', q', hs_bwd, rfl, ?_⟩
    intro h
    have hid : (pullback.congrHom h.symm
        (rfl : Space.toYonedaId B T hT G.obj =
          Space.toYonedaId B T hT G.obj)).hom =
        𝟙 (pullback p.base (Space.toYonedaId B T hT G.obj)) :=
      _root_.Stacks.CategoryTheory.Limits.pullback.congrHom_rfl p.base
        (Space.toYonedaId B T hT G.obj)
    rw [hid, Category.id_comp]
  refine ⟨NatIso.ofComponents (fun U => Equiv.toIso {
    toFun := fun s => ⟨(Space.relativeHomSections B T hT F.obj G.obj
        (yoneda.obj Q) (Space.toYonedaId B T hT F.obj)
        (Space.toYonedaId B T hT G.obj) F.property G.property
        (isAlgebraicSpace_yoneda B T hT Q) U.unop).symm
      (Space.relativeIsomForward B T hT F.obj G.obj (yoneda.obj Q)
        (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
        F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U.unop s),
      by
        rw [Space.mem_isomSubfunctor_iff B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U.unop]
        rw [Equiv.apply_symm_apply]
        exact fwdIso _
          (Space.relativeIsomBackward B T hT F.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U.unop s)
          (Space.relativeIsom_base_eq B T hT F.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U.unop s)
          (Space.relativeIsom_forward_comp_backward B T hT F.obj G.obj
            (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U.unop s)
          (Space.relativeIsom_backward_comp_forward B T hT F.obj G.obj
            (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U.unop s)⟩
    invFun := fun t => Classical.choose (mkOfIso U.unop
      (Space.relativeHomSections B T hT F.obj G.obj (yoneda.obj Q)
        (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
        F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U.unop t.1)
      ((Space.mem_isomSubfunctor_iff B T hT F.obj G.obj (yoneda.obj Q)
        (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
        F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U.unop
        t.1).mp t.2))
    left_inv := by
      intro s
      dsimp only
      set p' := Space.relativeHomSections B T hT F.obj G.obj (yoneda.obj Q)
        (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
        F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U.unop
        ((Space.relativeHomSections B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q)
          U.unop).symm
          (Space.relativeIsomForward B T hT F.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U.unop s))
        with hp'
      have ht : (Space.relativeIsomForward B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q)
          U.unop s).IsRelativeIso :=
        fwdIso _
          (Space.relativeIsomBackward B T hT F.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U.unop s)
          (Space.relativeIsom_base_eq B T hT F.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U.unop s)
          (Space.relativeIsom_forward_comp_backward B T hT F.obj G.obj
            (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U.unop s)
          (Space.relativeIsom_backward_comp_forward B T hT F.obj G.obj
            (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U.unop s)
      have hp'iso : p'.IsRelativeIso := by
        rw [hp', Equiv.apply_symm_apply]
        exact ht
      obtain ⟨hfwd, g, hg, hg', q', hbwd_eq, hq'base, hq'mor⟩ :=
        Classical.choose_spec (mkOfIso U.unop p' hp'iso)
      have hp'eq : p' = Space.relativeIsomForward B T hT F.obj G.obj
          (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U.unop s :=
        Equiv.apply_symm_apply _ _
      have hb_p' : p'.base =
          (Space.relativeIsomBackward B T hT F.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q)
            U.unop s).base := by
        rw [hp'eq]
        exact Space.relativeIsom_base_eq B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U.unop s
      have h1_p' : Space.RelativeMorphism.comp p'
          (Space.relativeIsomBackward B T hT F.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U.unop s)
          hb_p' =
          Space.RelativeMorphism.identity (Space.toYonedaId B T hT F.obj)
            (yonedaEquiv.symm
              ((Space.relativeIsomProjection B T hT F.obj G.obj (yoneda.obj Q)
                (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
                F.property G.property (isAlgebraicSpace_yoneda B T hT Q)).app
                (op U.unop) s)) := by
        convert Space.relativeIsom_forward_comp_backward B T hT F.obj G.obj
          (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U.unop s
          using 2
      have h2_p' : Space.RelativeMorphism.comp
          (Space.relativeIsomBackward B T hT F.obj G.obj (yoneda.obj Q)
            (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
            F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U.unop s)
          p' hb_p'.symm =
          Space.RelativeMorphism.identity (Space.toYonedaId B T hT G.obj)
            (yonedaEquiv.symm
              ((Space.relativeIsomProjection B T hT F.obj G.obj (yoneda.obj Q)
                (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
                F.property G.property (isAlgebraicSpace_yoneda B T hT Q)).app
                (op U.unop) s)) := by
        convert Space.relativeIsom_backward_comp_forward B T hT F.obj G.obj
          (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U.unop s
          using 2
      refine isomExt U.unop ?_ ?_
      · exact hfwd.trans hp'eq
      · exact hbwd_eq.trans (bwdEq _ _ _ hb_p' h1_p' h2_p' hq'base g hg hg'
          (hq'mor hq'base))
    right_inv := by
      intro t
      apply Subtype.ext
      show (Space.relativeHomSections B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q)
          U.unop).symm
        (Space.relativeIsomForward B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U.unop
          (Classical.choose (mkOfIso U.unop
            (Space.relativeHomSections B T hT F.obj G.obj (yoneda.obj Q)
              (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
              F.property G.property (isAlgebraicSpace_yoneda B T hT Q)
              U.unop t.1)
            ((Space.mem_isomSubfunctor_iff B T hT F.obj G.obj (yoneda.obj Q)
              (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
              F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U.unop
              t.1).mp t.2)))) = t.1
      have hfwd := (Classical.choose_spec (mkOfIso U.unop
        (Space.relativeHomSections B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U.unop t.1)
        ((Space.mem_isomSubfunctor_iff B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q) U.unop
          t.1).mp t.2))).1
      rw [hfwd]
      exact Equiv.symm_apply_apply _ _ }) ?_⟩
  intro X Y f
  ext s
  apply Subtype.ext
  show (Space.relativeHomSections B T hT F.obj G.obj (yoneda.obj Q)
      (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
      F.property G.property (isAlgebraicSpace_yoneda B T hT Q) Y.unop).symm
    (Space.relativeIsomForward B T hT F.obj G.obj (yoneda.obj Q)
      (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
      F.property G.property (isAlgebraicSpace_yoneda B T hT Q) Y.unop
      (I.map f s)) =
    (Space.relativeHom B T hT F.obj G.obj (yoneda.obj Q)
      (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
      F.property G.property (isAlgebraicSpace_yoneda B T hT Q)).map f
      ((Space.relativeHomSections B T hT F.obj G.obj (yoneda.obj Q)
        (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
        F.property G.property (isAlgebraicSpace_yoneda B T hT Q) X.unop).symm
        (Space.relativeIsomForward B T hT F.obj G.obj (yoneda.obj Q)
          (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
          F.property G.property (isAlgebraicSpace_yoneda B T hT Q) X.unop s))
  apply (Space.relativeHomSections B T hT F.obj G.obj (yoneda.obj Q)
    (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
    F.property G.property (isAlgebraicSpace_yoneda B T hT Q) Y.unop).injective
  rw [Equiv.apply_symm_apply]
  exact Eq.trans (mapFwdBwd f.unop s).1
    (Eq.trans (congrArg
      (Space.RelativeMorphism.restrict (yoneda.map f.unop))
      (Equiv.apply_symm_apply _ _).symm)
      (Space.relativeHomSections_map B T hT F.obj G.obj (yoneda.obj Q)
        (Space.toYonedaId B T hT F.obj) (Space.toYonedaId B T hT G.obj)
        F.property G.property (isAlgebraicSpace_yoneda B T hT Q) f.unop _).symm)

end HodgeAtoms.Stack
