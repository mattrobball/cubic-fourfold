module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

private theorem sliceExtension_comp_toBase_eq
    {S : Scheme.{0}}
    {M₀ M₁ B₀ : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
    (hM_eq : M₀ = M₁)
    (hMG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (M₁.obj ⟨T⟩))
    (hMS : M₁.IsStack (Scheme.fppfTopology.over S))
    (hBG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (B₀.obj ⟨T⟩))
    (hBS : B₀.IsStack (Scheme.fppfTopology.over S))
    (p₀ : M₀ ⟶ B₀)
    (iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension M₀))
    (iB : B₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension B₀))
    (p : sliceExtension M₀ ⟶ (StackOver.ofSlice B₀ hBG hBS).X.toSchPseudofunctor)
    (ip : iM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)
    (hSliceM : IsSliceInclusion.{1, 0, 0, 1} M₀ iM)
    (hSliceB : IsSliceInclusion.{1, 0, 0, 1} B₀ iB) :
    (Eq.rec
      (motive := fun X _ => X ⟶ (StackOver.ofSlice B₀ hBG hBS).X.toSchPseudofunctor)
      p (congrArg sliceExtension hM_eq)).vcomp
      (StackOver.ofSlice B₀ hBG hBS).toBase =
      (StackOver.ofSlice M₁ hMG hMS).toBase := by
  subst hM_eq
  apply strongTrans_eq_of_pt
  intro T x
  rcases hSliceM with ⟨hiM, -⟩
  rcases hSliceB with ⟨hiB, -⟩
  let g : T ⟶ S := SliceExtension.g x
  let x₀ : M₀.obj ⟨op (Over.mk g)⟩ := (SliceExtension.base_eq x).symm ▸ x.1.fiber
  have hx_eq : (iM.app ⟨op (Over.mk g)⟩).toFunctor.obj x₀ = x := by
    rw [hiM (Over.mk g)]
    exact SliceExtension.mk_eta x
  have hip : (p.app ⟨op T⟩).toFunctor.obj ((iM.app ⟨op (Over.mk g)⟩).toFunctor.obj x₀) ≅
      (iB.app ⟨op (Over.mk g)⟩).toFunctor.obj ((p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj x₀) :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ip ⟨op (Over.mk g)⟩)).app x₀
  have hpx : (p.app ⟨op T⟩).toFunctor.obj x ≅
      (iB.app ⟨op (Over.mk g)⟩).toFunctor.obj ((p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj x₀) :=
    eqToIso (congrArg ((p.app ⟨op T⟩).toFunctor.obj) hx_eq.symm) ≪≫ hip
  have h1 := SliceExtension.g_eq_of_hom hpx.hom
  change SliceExtension.g ((p.app ⟨op T⟩).toFunctor.obj x) = g
  rw [h1, hiB (Over.mk g)]
  rfl

/-- Transfer the extra predicate on a stable-map universal comparison square while exposing the
slice presentations of `B` and `C` and the compatibility of `p` and `q` with the structure maps to
`Spec ℂ`. -/
@[blueprint "stable_map_universal_square_mono_slice"]
theorem stableMapUniversalSquareWith_mono_slice
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {P Q : ∀ {B C : StackInGroupoids.{0}},
      StackInGroupoids.Hom (stableMapDMRealization Y n β).X B →
      StackInGroupoids.Hom C B → Prop}
    (hPQ : ∀ (hBG : ∀ T : (Over (Spec (.of ℂ)))ᵒᵖ,
        IsGroupoid ((prestableCurveStack n (Spec (.of ℂ))).obj ⟨T⟩))
      (hBS : (prestableCurveStack n (Spec (.of ℂ))).IsStack
        (Scheme.fppfTopology.over (Spec (.of ℂ))))
      (hCG : ∀ T : (Over (Spec (.of ℂ)))ᵒᵖ,
        IsGroupoid (((universalPrestableCurve.{0} n).over (Spec (.of ℂ))).obj ⟨T⟩))
      (hCS : ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))).IsStack
        (Scheme.fppfTopology.over (Spec (.of ℂ))))
      (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X
        (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X)
      (q : StackInGroupoids.Hom
        (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X
        (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X),
      p.vcomp (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).toBase =
        (stableMapDMRealization Y n β).toBase →
      q.vcomp (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).toBase =
        (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).toBase →
      P p q → Q p q)
    (h : stableMapUniversalSquareWith Y n β (some P)) :
    stableMapUniversalSquareWith Y n β (some Q) := by
  have h' := Eq.mp (stableMapUniversalSquareWith_eq Y n β (some P) none none) h
  refine Eq.mpr (stableMapUniversalSquareWith_eq Y n β (some Q) none none) ?_
  refine h'.elim fun p₀ h₁ => h₁.elim fun mp h₂ => h₂.elim fun hBG h₃ =>
    h₃.elim fun hBS h₄ => h₄.elim fun hCG h₅ => h₅.elim fun hCS h₆ =>
    h₆.elim fun iM h₇ => h₇.elim fun iB h₈ => h₈.elim fun iC h₉ =>
    h₉.elim fun p h₁₀ => h₁₀.elim fun q h₁₁ => h₁₁.elim fun bCurve h₁₂ =>
    h₁₂.elim fun ib h₁₃ => h₁₃.elim fun ip h₁₄ => h₁₄.elim fun iq hData => ?_
  have hPOver := sliceExtension_comp_toBase_eq
    rfl
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
    hBG hBS p₀ iM iB p ip hData.1 hData.2.1
  have hQOver := sliceExtension_comp_toBase_eq rfl hCG hCS hBG hBS
    ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))) iC iB q iq
    hData.2.2.1 hData.2.1
  exact ⟨p₀, mp, hBG, hBS, hCG, hCS,
    iM, iB, iC, p, q, bCurve, ib, ip, iq,
    hData.1, hData.2.1, hData.2.2.1, hData.2.2.2.1, hData.2.2.2.2.1, hData.2.2.2.2.2.1,
    hData.2.2.2.2.2.2.1, hData.2.2.2.2.2.2.2.1, hData.2.2.2.2.2.2.2.2.1,
    hData.2.2.2.2.2.2.2.2.2.1, hData.2.2.2.2.2.2.2.2.2.2.1,
    hPQ hBG hBS hCG hCS _ _ hPOver hQOver hData.2.2.2.2.2.2.2.2.2.2.2⟩

end HodgeAtoms.Stack
