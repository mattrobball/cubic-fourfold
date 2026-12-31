module

public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_slice_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_slice_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_slice_transition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_marked_presheaf
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.bundle_extension

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Stack

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A compatible family of invertible sheaves on marked tests descends when
marks pull back and exist fppf locally. The comparison remembers every mark. -/
theorem contact_cartesian_descent {Q : StackInGroupoids.{0}}
    (Sec : Q.toSchPseudofunctor.CoGrothendieck → Type 0)
    (stable : ∀ {x y : Q.toSchPseudofunctor.CoGrothendieck}, (x ⟶ y) → Sec y → Nonempty (Sec x))
    (cover : ∀ x, ∃ (y : Q.toSchPseudofunctor.CoGrothendieck) (k : y ⟶ x),
      Flat k.base ∧ LocallyOfFinitePresentation k.base ∧ Surjective k.base ∧ Nonempty (Sec y))
    (M : ∀ x : Q.toSchPseudofunctor.CoGrothendieck, Sec x → x.base.Modules)
    (hM : ∀ x s, TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible x.base (M x s))
    (c : ∀ {x y : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (_s : Sec x) (_t : Sec y),
      (Scheme.Modules.pullback k.base).obj (M y _t) ≅ M x _s)
    (hi : ∀ x s, (c (𝟙 x) s s).hom = (Scheme.Modules.pullbackId x.base).hom.app (M x s))
    (hc : ∀ {x y z : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (l : y ⟶ z)
        (s : Sec x) (t : Sec y) (u : Sec z),
      (c (k ≫ l) s u).hom = (Scheme.Modules.pullbackComp k.base l.base).inv.app (M z u) ≫
        (Scheme.Modules.pullback k.base).map (c l t u).hom ≫ (c k s t).hom) :
    ∃ B : StackFiniteLocallyFreeModule Q, (∀ x t, (B.pullback x).rank t = 1) ∧
      ∃ e : ∀ x (s : Sec x), (B.pullback x).obj ≅ M x s,
        ∀ {x y : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (s : Sec x) (t : Sec y),
          (stackFiniteLocallyFree_trans B k).hom.hom ≫ (e x s).hom =
            eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj k.base (B.pullback y)) ≫
            (Scheme.Modules.pullback k.base).map (e y t).hom ≫ (c k s t).hom := by
  classical
  let P : ObjectProperty Q.toSchPseudofunctor.CoGrothendieck := fun x => Nonempty (Sec x)
  have st : ∀ ⦃x y⦄, (x ⟶ y) → P y → P x := fun _ _ a h => h.elim (stable a)
  obtain ⟨N, i, hi'⟩ := contact_marked_presheaf Sec stable M c hi hc
  have chart : ∀ (x : Q.toSchPseudofunctor.CoGrothendieck) (p : P x),
      ∃ L : FiniteLocallyFreeSheaf x.base, (∀ v, L.rank v = 1) ∧
        Nonempty ((PresheafOfModules.pushforward₀
          (P.lift (Over.forget x) (fun z => st z.hom p)) _).obj N ≅
          (PresheafOfModules.pushforward₀ (Over.post
            (Pseudofunctor.CoGrothendieck.forget Q.toSchPseudofunctor) (X := x)) _).obj
              L.obj.bigPresheaf) := by
    intro x p
    obtain ⟨s⟩ := p
    let L : InvertibleSheaf x.base := ⟨M x s, hM x s⟩
    exact ⟨(InvertibleSheaf.toFiniteLocallyFree x.base).obj L,
      InvertibleSheaf.rank_toFiniteLocallyFree_apply L, ⟨i x s⟩⟩
  obtain ⟨B, hr, ⟨E⟩⟩ := exists_stackBundle_of_covering_sieve P st (by
    intro x
    obtain ⟨y, k, hf, hl, hs, p⟩ := cover x
    exact ⟨⟨y, p⟩, k, hf, hl, hs⟩) 1 N (contact_slice_sheaf P st 1 N chart) chart
  let j := fun x (s : Sec x) =>
    (PresheafOfModules.pushforward₀ (P.lift (Over.forget x) (fun z => stable z.hom s)) _).mapIso E ≪≫ i x s
  choose e he using fun x (s : Sec x) => contact_slice_representation B x (M x s) (j x s)
  refine ⟨B, hr, e, ?_⟩
  intro x y k s t
  apply contact_slice_transition B k (c k s t) (e x s) (e y t)
  intro z b
  rw [← he x s b, ← he y t (b ≫ k), ← hi' k b s t]
  let w := op (Over.mk (b ≫ k))
  have h := congrArg (fun f => f.app w) (i y t).hom_inv_id
  change E.hom.app (op (⟨z, stable b s⟩ : P.FullSubcategory)) ≫ (i x s).hom.app (op (Over.mk b)) =
    (E.hom.app (op (⟨z, stable b s⟩ : P.FullSubcategory)) ≫ (i y t).hom.app w) ≫
      (i y t).inv.app w ≫ (i x s).hom.app (op (Over.mk b))
  simp only [PresheafOfModules.comp_app, PresheafOfModules.id_app] at h
  rw [Category.assoc, ← Category.assoc ((i y t).hom.app w), h, Category.id_comp]

end HodgeAtoms
