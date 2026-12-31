module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.common_frame_point
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import Mathlib.AlgebraicGeometry.PullbackCarrier

public section
open CategoryTheory AlgebraicGeometry Opposite Bicategory Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Choose a common frame at a field point of a stack over the source. Every
further ambient refinement through the chosen point admits a field lift
that preserves both prescribed arrows to the original frames. -/
theorem regularSpecialization_fieldRefinement {N X S : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S} (π : StackInGroupoids.Hom N X)
    (hX : IsDeligneMumford X) (d c : RelativeConeEmbeddingChart p)
    (z : N.toSchPseudofunctor.CoGrothendieck)
    (u : (map π).obj z ⟶ d.point) (v : (map π).obj z ⟶ c.point)
    {F : Type} [Field F] (hx : Nonempty (z.base ≅ Spec (.of F))) :
    ∃ (e : RelativeConeEmbeddingChart p) (_ : IsAffine e.P) (_ : IsAffine e.U)
      (b : NormalSheafChartChange p coneSchemeMapComp e d)
      (a : NormalSheafChartChange p coneSchemeMapComp e c)
      (chart : StackInGroupoids.Hom (schemeStack e.P)
        (twoFibreProductStack d.toTarget c.toTarget))
      (_ : IsRepresentableWith (HoldsViaSome @Etale) chart)
      (_ : Nonempty (chart ≫ TauCeti.Stack.twoFiberProduct.fst d.toTarget c.toTarget ≅
        schemeStackMap b.ambient.ambientMap))
      (_ : Nonempty (chart ≫ TauCeti.Stack.twoFiberProduct.snd d.toTarget c.toTarget ≅
        schemeStackMap a.ambient.ambientMap)) (o : e.U),
      let pt := fun (D : RelativeConeEmbeddingChart p)
        (q : NormalSheafChartChange p coneSchemeMapComp e D) =>
        (show e.point ⟶ D.point from
          (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor e.U).map
            ((q.sourceCell.hom.as.app ⟨op e.U⟩).toNatTrans.app ⟨⟨𝟙 e.U⟩⟩) ≫
            (map D.toSource).map (schemeStackHomT e.U (𝟙 e.U ≫ q.ambient.chartMap)))
      ∀ {H : Scheme.{0}} (h : H ⟶ e.P), e.i o ∈ Set.range h →
        ∃ (L : Type) (_ : Field L) (w : N.toSchPseudofunctor.CoGrothendieck)
          (_ : Nonempty (w.base ≅ Spec (.of L))) (f : w ⟶ z)
          (r : (map π).obj w ⟶ e.point) (y : w.base ⟶ H),
          y ≫ h = r.base ≫ e.i ∧ r ≫ pt d b = (map π).map f ≫ u ∧
            r ≫ pt c a = (map π).map f ≫ v := by
  obtain ⟨K, _, x, ⟨i⟩, g, e, hP, hU, b, a, s, hu, hv, chart, het, er, es⟩ :=
    regularSpecialization_commonFramePoint hX d c ((map π).obj z) u v hx
  let x₀ := i.inv default
  refine ⟨e, hP, hU, b, a, chart, het, er, es, s.base x₀, ?_⟩
  rintro pt H h ⟨y₀, hy₀⟩
  let j := s.base ≫ e.i
  obtain ⟨t, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := j) (g := h) x₀ y₀ hy₀.symm
  let P := pullback j h
  let l := P.fromSpecResidueField t
  let k := l ≫ pullback.fst j h
  let w : N.toSchPseudofunctor.CoGrothendieck :=
    ⟨Spec (P.residueField t), (N.toSchPseudofunctor.map (k ≫ g.base).op.toLoc).toFunctor.obj z.fiber⟩
  let f : w ⟶ z := ⟨k ≫ g.base, 𝟙 _⟩
  obtain ⟨q, hq, eq⟩ := StackBigFlatSite.factor_over _ X.isGroupoid ((map π).map f) g k rfl
  refine ⟨P.residueField t, inferInstance, w, ⟨Iso.refl _⟩, f, q ≫ s, l ≫ pullback.snd j h, ?_, ?_, ?_⟩
  · change (l ≫ pullback.snd j h) ≫ h = (q.base ≫ s.base) ≫ e.i
    rw [hq, Category.assoc, ← pullback.condition, ← Category.assoc]
    exact (Category.assoc k s.base e.i).symm
  · rw [Category.assoc, hu, ← Category.assoc, eq]
  · rw [Category.assoc, hv, ← Category.assoc, eq]

end HodgeAtoms.Stack
