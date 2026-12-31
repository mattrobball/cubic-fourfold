module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono.algspace_coproduct_mono
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono.underlying_coproduct

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The legs of any coproduct of a finite family of objects of the slice `X_et/U` are
monomorphisms. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono_mono"]
theorem affineSlice_coproductFamily_mono (X : StackInGroupoids.{u})
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (n : ℕ) (W' : Fin n → Over U)
    (W : Over U) (j : ∀ k, W' k ⟶ W) (hcol : Nonempty (IsColimit (Cofan.mk W j))) :
    ∀ k, Mono (j k) := by
  intro k
  obtain ⟨hund⟩ := affineSlice_coproductFamily_underlying_isColimit X U n W' W j hcol
  have hφmono : Mono (EtaleSiteHom.φ (j k).left) :=
    affineSlice_algSpaceCoproduct_mono (fun k => (W' k).left.V) W.left.V
      (fun k => EtaleSiteHom.φ (j k).left) hund k
  have comp_α_hom : ∀ {A B C : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      (f : A ⟶ B) (g : B ⟶ C) (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T),
      (EtaleSiteHom.α (f ≫ g) T x).hom =
        (EtaleSiteHom.α f T x).hom ≫
          (EtaleSiteHom.α g T ((EtaleSiteHom.φ f).hom.app T x)).hom := by
    intro A B C f g T x
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (f ≫ g).iso ⟨T⟩)).hom.app (ULift.up (Discrete.mk x)) = _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  have hmono_left : Mono (j k).left := by
    constructor
    intro Z a b hab
    obtain ⟨φa, isoa⟩ := a
    obtain ⟨φb, isob⟩ := b
    have hφ : φa = φb := by
      apply hφmono.right_cancellation
      exact congrArg EtaleSiteHom.φ hab
    subst hφ
    refine EtaleSiteHom.ext_α rfl ?_
    intro T x
    apply heq_of_eq
    apply (cancel_mono ((j k).left.α T (φa.hom.app T x)).hom).mp
    have e1 : (EtaleSiteHom.α ((⟨φa, isoa⟩ : Z ⟶ (W' k).left) ≫ (j k).left) T x).hom ≍
        (EtaleSiteHom.α ((⟨φa, isob⟩ : Z ⟶ (W' k).left) ≫ (j k).left) T x).hom := by
      rw [hab]
    have c1 := comp_α_hom (⟨φa, isoa⟩ : Z ⟶ (W' k).left) (j k).left T x
    have c2 := comp_α_hom (⟨φa, isob⟩ : Z ⟶ (W' k).left) (j k).left T x
    exact eq_of_heq ((heq_of_eq c1).symm.trans (e1.trans (heq_of_eq c2)))
  constructor
  intro Z g₁ g₂ h
  obtain ⟨l₁, w₁⟩ := g₁
  obtain ⟨l₂, w₂⟩ := g₂
  congr 1
  · exact hmono_left.right_cancellation l₁ l₂ (congrArg Over.Hom.left h)
  · exact Subsingleton.elim _ _

end HodgeAtoms.Stack
