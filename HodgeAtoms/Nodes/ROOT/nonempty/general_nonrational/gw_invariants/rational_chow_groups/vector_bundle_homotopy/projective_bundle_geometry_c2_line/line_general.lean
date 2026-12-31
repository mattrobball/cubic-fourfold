module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.line_transition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_dual_to_etale_of_carrier_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c_pullback_map_helpers.stack_finite_locally_free_carrier_iso_of_pullback_iso

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A commuting square of sheaves of modules between finite locally free sheaves is a commuting
square of finite locally free sheaves. -/
theorem finiteLocallyFree_pullback_square {T' T : Scheme.{u}} (g : T' ⟶ T)
    {A B : FiniteLocallyFreeSheaf T} {A' B' : FiniteLocallyFreeSheaf T'} (i : A ⟶ B)
    (i₁ : A' ⟶ B') (a : (FiniteLocallyFreeSheaf.pullback g).obj A ≅ A')
    (b : (FiniteLocallyFreeSheaf.pullback g).obj B ≅ B')
    (h : a.hom.hom ≫ i₁.hom = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g A) ≫
      (Scheme.Modules.pullback g).map i.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g B).symm ≫ b.hom.hom) :
    a.hom ≫ i₁ = (FiniteLocallyFreeSheaf.pullback g).map i ≫ b.hom := by
  apply ObjectProperty.hom_ext
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    FiniteLocallyFreeSheaf.pullback_map_hom]
  simpa only [Category.assoc] using h

/-- The transition isomorphisms of the pullback of a tensor product are those of the tensor
product of the pullbacks. -/
theorem stackFiniteLocallyFree_trans_pullback_tensor {Z X : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom Z X) (F L : StackFiniteLocallyFreeModule X)
    {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) :
    stackFiniteLocallyFree_trans
        (stackFiniteLocallyFree_pullback q (stackFiniteLocallyFree_tensor F L)) f =
      stackFiniteLocallyFree_trans (stackFiniteLocallyFree_tensor
        (stackFiniteLocallyFree_pullback q F) (stackFiniteLocallyFree_pullback q L)) f := by
  have h1 := stackFiniteLocallyFree_trans_pullback q (stackFiniteLocallyFree_tensor F L) f
  have h2 := stackFiniteLocallyFree_trans_tensor F L
    ((Pseudofunctor.CoGrothendieck.map q).map f)
  have h3 := stackFiniteLocallyFree_trans_tensor
    (stackFiniteLocallyFree_pullback q F) (stackFiniteLocallyFree_pullback q L) f
  rw [stackFiniteLocallyFree_trans_pullback q F f, stackFiniteLocallyFree_trans_pullback q L f]
    at h3
  exact h1.trans (h2.trans h3.symm)

/-- Let `M`, `M'`, `A`, `B` be finite locally free modules on a stack, with monomorphisms
`M ⟶ A ⊗ B` and maps `M' ⟶ A` at all points, compatible with the transition isomorphisms. If at
every point `M ⟶ A ⊗ B` factors through an isomorphism of `M` with `M' ⊗ B`, then `M` is
isomorphic to `M' ⊗ B` on the stack, and so are the duals. -/
theorem stackFiniteLocallyFree_carrierIso_of_inclusions {Z : StackInGroupoids.{u}}
    (M M' A B : StackFiniteLocallyFreeModule Z)
    (i : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, M.pullback y ⟶ A.pullback y ⊗ B.pullback y)
    (hi : ∀ y, Mono (i y))
    (i' : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, M'.pullback y ⟶ A.pullback y)
    (ni : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (stackFiniteLocallyFree_trans M f).hom ≫ i y' =
        (FiniteLocallyFreeSheaf.pullback f.base).map (i y) ≫
          (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_tensor A B) f).hom)
    (ni' : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (stackFiniteLocallyFree_trans M' f).hom ≫ i' y' =
        (FiniteLocallyFreeSheaf.pullback f.base).map (i' y) ≫
          (stackFiniteLocallyFree_trans A f).hom)
    (hk : ∀ y : Z.toSchPseudofunctor.CoGrothendieck,
      ∃ k : M.pullback y ≅ M'.pullback y ⊗ B.pullback y, i y = k.hom ≫ i' y ▷ B.pullback y) :
    Nonempty (M.carrier ≅ (stackFiniteLocallyFree_tensor M' B).carrier) ∧
      Nonempty ((stackFiniteLocallyFree_dual M).carrier ≅
        (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_tensor M' B)).carrier) := by
  choose k hk using hk
  have hn : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).mapIso (k y) ≪≫
          stackFiniteLocallyFree_trans (stackFiniteLocallyFree_tensor M' B) f =
        stackFiniteLocallyFree_trans M f ≪≫ k y' := by
    intro y' y f
    have c := ni f
    rw [stackFiniteLocallyFree_trans_tensor, stackProjectiveBundlePullbackTensorIso_eq_μIso] at c
    rw [stackFiniteLocallyFree_trans_tensor, stackProjectiveBundlePullbackTensorIso_eq_μIso]
    have := hi y'
    exact tensorIso_transition (FiniteLocallyFreeSheaf.pullback f.base) (i y) (i' y) (k y) (hk y)
      (i y') (i' y') (k y') (hk y') _ _ _ _ c (ni' f)
  obtain ⟨a, -⟩ := stackFiniteLocallyFree_carrierIso_of_pullbackIso (M₀ := M)
    (M₁ := stackFiniteLocallyFree_tensor M' B) k hn
  exact ⟨⟨a⟩, stackFiniteLocallyFree_dual_carrierIso_of_pullbackIso (M₀ := M)
    (M₁ := stackFiniteLocallyFree_tensor M' B) k hn⟩

/-- Let `T` be a finite locally free sheaf on `P` with maps to the pullback of `F` along `p : P ⟶ X`
at all points, compatible with the transition isomorphisms. Pulling back along `e : Z ⟶ P` gives
such maps from the pullback of `T` to the pullback of `F` along the composite `Z ⟶ X`. -/
theorem exists_pullback_inclusion {Z P X : StackInGroupoids.{u}}
    (e : Z.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
    (p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (he : e ≫ p = q)
    (T : StackFiniteLocallyFreeModule P) (F : StackFiniteLocallyFreeModule X)
    (I : ∀ y : P.toSchPseudofunctor.CoGrothendieck,
      T.pullback y ⟶ (stackFiniteLocallyFree_pullback p F).pullback y)
    (nI : ∀ {y' y : P.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (stackFiniteLocallyFree_trans T f).hom ≫ I y' =
        (FiniteLocallyFreeSheaf.pullback f.base).map (I y) ≫
          (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback p F) f).hom) :
    ∃ i' : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
        (stackFiniteLocallyFree_pullback e T).pullback z ⟶
          (stackFiniteLocallyFree_pullback q F).pullback z,
      (∀ z, HEq (i' z).hom (I ((Pseudofunctor.CoGrothendieck.map e).obj z)).hom) ∧
      ∀ {z' z : Z.toSchPseudofunctor.CoGrothendieck} (f : z' ⟶ z),
        (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback e T) f).hom ≫ i' z' =
          (FiniteLocallyFreeSheaf.pullback f.base).map (i' z) ≫
            (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback q F) f).hom := by
  subst he
  refine ⟨fun z => I ((Pseudofunctor.CoGrothendieck.map e).obj z),
    fun _ => HEq.rfl, ?_⟩
  intro z' z f
  have hm : (Pseudofunctor.CoGrothendieck.map (e ≫ p)).map f =
      (Pseudofunctor.CoGrothendieck.map p).map ((Pseudofunctor.CoGrothendieck.map e).map f) :=
    (Functor.congr_hom (Pseudofunctor.CoGrothendieck.map_comp_eq e p) f).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  have b := nI ((Pseudofunctor.CoGrothendieck.map e).map f)
  have h1 := stackFiniteLocallyFree_trans_pullback e T f
  have h0 : HEq (stackFiniteLocallyFree_trans F
        ((Pseudofunctor.CoGrothendieck.map (e ≫ p)).map f))
      (stackFiniteLocallyFree_trans F
        ((Pseudofunctor.CoGrothendieck.map p).map ((Pseudofunctor.CoGrothendieck.map e).map f))) := by
    have h : ∀ {x' x : X.toSchPseudofunctor.CoGrothendieck} (a b : x' ⟶ x), a = b →
        HEq (stackFiniteLocallyFree_trans F a) (stackFiniteLocallyFree_trans F b) := by
      rintro x' x a b rfl
      rfl
    exact h _ _ hm
  have h3 : stackFiniteLocallyFree_trans F ((Pseudofunctor.CoGrothendieck.map (e ≫ p)).map f) =
      stackFiniteLocallyFree_trans F
        ((Pseudofunctor.CoGrothendieck.map p).map ((Pseudofunctor.CoGrothendieck.map e).map f)) :=
    eq_of_heq h0
  have h2 := (stackFiniteLocallyFree_trans_pullback (e ≫ p) F f).trans (h3.trans
    (stackFiniteLocallyFree_trans_pullback p F ((Pseudofunctor.CoGrothendieck.map e).map f)).symm)
  exact (congrArg (fun t => t.hom ≫ _) h1).trans (b.trans (congrArg (fun t => _ ≫ t.hom) h2.symm))

end HodgeAtoms.Stack
