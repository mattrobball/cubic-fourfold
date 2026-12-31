module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono.chart_colimit_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono.chart_colimit_unique

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Colimit half of the coproduct chart from an algebraic-space coproduct: a chart over `U`
presented by an algebraic-space coproduct of the underlying algebraic spaces of the family,
whose legs over `U` are compatible with the coproduct inclusions, is the coproduct of the
family in the slice of charts over `U`. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono_exists.chart_colimit"]
theorem affineSlice_chartCoproduct_colimit_of_algSpaceCoproduct (X : StackInGroupoids.{u})
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (n : ℕ) (W' : Fin n → Over U)
    (S : AlgSpace.{u}) (inj : ∀ k, (W' k).left.V ⟶ S)
    (hcol : IsColimit (Cofan.mk S inj))
    (Vchart : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (leg : ∀ k, (W' k).left ⟶ Vchart) (hV : Vchart ⟶ U)
    (ψ : Vchart.V ≅ S)
    (hφ : ∀ k, EtaleSiteHom.φ (leg k) ≫ ψ.hom = inj k)
    (hleg : ∀ k, leg k ≫ hV = (W' k).hom) :
    Nonempty (IsColimit (Cofan.mk (Over.mk hV) (fun k => Over.homMk (leg k) (hleg k)))) := by
  classical
  -- Existence in the slice: the chart descender from the existence half, with its triangle
  -- over `U` forced by the uniqueness half applied over `U`.
  have hstep : ∀ (Z : Over U) (f : ∀ k, W' k ⟶ Z),
      ∃ h : Over.mk hV ⟶ Z,
        ∀ k, Over.homMk (leg k) (hleg k) ≫ h = f k := by
    intro Z f
    obtain ⟨h, hh⟩ := affineSlice_chartCoproduct_exists_of_algSpaceCoproduct X U n W' S inj
      hcol Vchart leg hV ψ hφ hleg Z.left (fun k => (f k).left)
    have htri : h ≫ Z.hom = hV := by
      apply affineSlice_chartCoproduct_unique_of_algSpaceCoproduct X U n W' S inj hcol
        Vchart leg hV ψ hφ hleg U (h ≫ Z.hom) hV (fun k => (W' k).hom)
      · intro k
        rw [← Category.assoc, hh k]
        exact (f k).w
      · intro k
        exact hleg k
    exact ⟨Over.homMk h htri, fun k => Over.OverMorphism.ext (hh k)⟩
  -- Uniqueness in the slice, from the uniqueness half at chart level.
  have huniq : ∀ (Z : Over U) (f : ∀ k, W' k ⟶ Z) (a b : Over.mk hV ⟶ Z),
      (∀ k, Over.homMk (leg k) (hleg k) ≫ a = f k) →
      (∀ k, Over.homMk (leg k) (hleg k) ≫ b = f k) → a = b := by
    intro Z f a b ha hb
    apply Over.OverMorphism.ext
    apply affineSlice_chartCoproduct_unique_of_algSpaceCoproduct X U n W' S inj hcol
      Vchart leg hV ψ hφ hleg Z.left a.left b.left (fun k => (f k).left)
    · intro k
      exact congrArg (fun mm : W' k ⟶ Z => mm.left) (ha k)
    · intro k
      exact congrArg (fun mm : W' k ⟶ Z => mm.left) (hb k)
  refine ⟨Cofan.IsColimit.mk (Cofan.mk (Over.mk hV)
      (fun k => Over.homMk (leg k) (hleg k)))
    (fun s => (hstep s.pt (s.inj)).choose)
    (fun s k => (hstep s.pt (s.inj)).choose_spec k)
    (fun s m hm => huniq s.pt s.inj m (hstep s.pt s.inj).choose hm
      (fun k => (hstep s.pt s.inj).choose_spec k))⟩

end HodgeAtoms.Stack
