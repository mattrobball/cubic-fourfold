module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.quotient_comparison
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.chart_square
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.equivalence_of_correspondence
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.quotient_comparison_maps
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.quotient_comparison_exists

/-!
# The quotient stack on two equivalent sites

Let `H` be an equivalence of sites which respects the topologies in both directions, and let the
sheaves `A`, `B` have the sections of `A'`, `B'` along `H`, possibly in another universe. Then the
total categories of the quotient stacks `[B/A]` and `[B'/A']` are equivalent over `H`, by a functor
which carries points of torsors to points of torsors.
-/

public section

universe w v u w' v' u'

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
  {C' : Type u'} [Category.{v'} C'] {J' : GrothendieckTopology C'}
  {A' B' : Sheaf J' AddCommGrpCat.{w'}} {d' : A' ⟶ B'}

/-- The quotient stacks on two equivalent sites of maps of sheaves with the same sections have
equivalent total categories, by a functor compatible with comparisons of the objects. -/
theorem exists_quotient_total_equivalence (H : C ⥤ C') [H.IsEquivalence] [H.IsContinuous J J']
    [H.IsCocontinuous J J'] [H.inv.IsContinuous J' J] [H.inv.IsCocontinuous J' J]
    (c₀ : ∀ S : C, A.obj.obj (op S) ≃+ A'.obj.obj (op (H.obj S)))
    (hc₀ : ∀ {S T : C} (f : S ⟶ T) (a : A.obj.obj (op T)),
      c₀ S (A.obj.map f.op a) = A'.obj.map (H.map f).op (c₀ T a))
    (c₁ : ∀ S : C, B.obj.obj (op S) ≃+ B'.obj.obj (op (H.obj S)))
    (hc₁ : ∀ {S T : C} (f : S ⟶ T) (b : B.obj.obj (op T)),
      c₁ S (B.obj.map f.op b) = B'.obj.map (H.map f).op (c₁ T b))
    (hd : ∀ (S : C) (a : A.obj.obj (op S)),
      c₁ S (d.hom.app (op S) a) = d'.hom.app (op (H.obj S)) (c₀ S a)) :
    ∃ (Φ : (abelianQuotientStack J A B d).CoGrothendieck ⥤
        (abelianQuotientStack J' A' B' d').CoGrothendieck)
      (r : ∀ y, QuotientComparison H c₀ c₁ y (Φ.obj y)), Φ.IsEquivalence ∧
        ∀ {y z} (m : y ⟶ z), (r y).Commutes (r z) m (Φ.map m) :=
  exists_equivalence_of_correspondence (QuotientComparison H c₀ c₁)
    (fun r s m n => r.Commutes s m n) (fun r => r.commutes_id) (fun h h' => h.comp h')
    (fun r s m => QuotientComparison.existsUnique_right hc₀ r s m)
    (fun r s n => QuotientComparison.existsUnique_left hc₀ r s n)
    (fun y => exists_quotientComparison_right hc₀ hc₁ hd y)
    (fun y' => exists_quotientComparison_left hc₀ hc₁ hd y')

/-- The quotient stacks on two equivalent sites of maps of sheaves with the same sections have
equivalent total categories over the sites, by a functor which carries points of torsors to points
of torsors and changes their values by the identification of the sections of `B` and `B'`. -/
theorem exists_quotient_total_equivalence_points (H : C ⥤ C') [H.IsEquivalence]
    [H.IsContinuous J J'] [H.IsCocontinuous J J'] [H.inv.IsContinuous J' J]
    [H.inv.IsCocontinuous J' J]
    (c₀ : ∀ S : C, A.obj.obj (op S) ≃+ A'.obj.obj (op (H.obj S)))
    (hc₀ : ∀ {S T : C} (f : S ⟶ T) (a : A.obj.obj (op T)),
      c₀ S (A.obj.map f.op a) = A'.obj.map (H.map f).op (c₀ T a))
    (c₁ : ∀ S : C, B.obj.obj (op S) ≃+ B'.obj.obj (op (H.obj S)))
    (hc₁ : ∀ {S T : C} (f : S ⟶ T) (b : B.obj.obj (op T)),
      c₁ S (B.obj.map f.op b) = B'.obj.map (H.map f).op (c₁ T b))
    (hd : ∀ (S : C) (a : A.obj.obj (op S)),
      c₁ S (d.hom.app (op S) a) = d'.hom.app (op (H.obj S)) (c₀ S a)) :
    ∃ (Φ : (abelianQuotientStack J A B d).CoGrothendieck ⥤
        (abelianQuotientStack J' A' B' d').CoGrothendieck)
      (β : Φ ⋙ Pseudofunctor.CoGrothendieck.forget _ ≅ Pseudofunctor.CoGrothendieck.forget _ ⋙ H),
      Φ.IsEquivalence ∧ PreservesQuotientPoints Φ β (fun x => c₁ x) := by
  obtain ⟨Φ, r, hΦ, hr⟩ := exists_quotient_total_equivalence H c₀ hc₀ c₁ hc₁ hd
  have hinv {y z} (m : y ⟶ z) : (Φ.map m).base ≫ (r z).base.inv = (r y).base.inv ≫ H.map m.base := by
    refine (cancel_mono (r z).base.hom).1 ?_
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, (hr m).base,
      Iso.inv_hom_id_assoc]
  let β : Φ ⋙ Pseudofunctor.CoGrothendieck.forget _ ≅
      Pseudofunctor.CoGrothendieck.forget _ ⋙ H :=
    NatIso.ofComponents (fun y => (r y).base.symm) (fun {y z} m => hinv m)
  let l (y) : Over.mk (𝟙 (Φ.obj y).base) ⟶
      Over.mk (H.map (Over.mk (𝟙 y.base)).hom ≫ (r y).base.hom) :=
    Over.homMk (r y).base.inv (by
      change (r y).base.inv ≫ H.map (𝟙 y.base) ≫ (r y).base.hom = 𝟙 _
      rw [H.map_id, Category.id_comp, Iso.inv_hom_id])
  let ψ (y) (p : QuotientPoint y) : QuotientPoint (Φ.obj y) :=
    ⟨(show sliceQuotientObjects J' A' B' d' (Φ.obj y).base from
      (Φ.obj y).fiber).torsor.sheaf.obj.map (l y).op ((r y).equiv _ p.val)⟩
  refine ⟨Φ, β, hΦ, ⟨ψ, fun {y z} m p q h => ?_, fun y p b hb => ?_⟩⟩
  · let u : (Over.map m.base).obj (Over.mk (𝟙 y.base)) ⟶ Over.mk (𝟙 z.base) :=
      Over.homMk m.base ((Category.comp_id _).trans (Category.id_comp _).symm)
    let u' : (Over.map (Φ.map m).base).obj (Over.mk (𝟙 (Φ.obj y).base)) ⟶
        Over.mk (𝟙 (Φ.obj z).base) :=
      Over.homMk (Φ.map m).base ((Category.comp_id _).trans (Category.id_comp _).symm)
    let t : (Over.map (Φ.map m).base).obj
        (Over.mk (H.map (Over.mk (𝟙 y.base)).hom ≫ (r y).base.hom)) ⟶
          Over.mk (H.map (Over.mk (𝟙 z.base)).hom ≫ (r z).base.hom) :=
      Over.homMk (H.map m.base) (by
        change H.map m.base ≫ H.map (𝟙 z.base) ≫ (r z).base.hom =
          (H.map (𝟙 y.base) ≫ (r y).base.hom) ≫ (Φ.map m).base
        rw [H.map_id, Category.id_comp, H.map_id, Category.id_comp, (hr m).base])
    have h₁ : SendsSection m p.val u q.val := ⟨h.eq⟩
    have h₂ := ((hr m).sends p.val u q.val h₁ t rfl).restrict (l y)
    have he : (Over.map (Φ.map m).base).map (l y) ≫ t = u' ≫ l z :=
      Over.OverMorphism.ext (hinv m).symm
    rw [he] at h₂
    exact ⟨(SendsSection.of_restrict.2 h₂).eq⟩
  · refine ⟨?_⟩
    refine ((show sliceQuotientObjects J' A' B' d' (Φ.obj y).base from
      (Φ.obj y).fiber).toB_natural (l y) _).symm.trans ?_
    refine congrArg (B'.obj.map (r y).base.inv.op) (((r y).toB _ p.val).trans ?_)
    exact congrArg (c₁ y.base) hb.eq

end HodgeAtoms.Stack
