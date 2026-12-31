module
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_projections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_proper.api
public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation_public.torsorQuotientCoconeDescent
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_moduli_space_exists
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_product.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Hom" => StackOver.Hom
set_option quotPrecheck false
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Choose presentations and their inverses simultaneously, preserving the
given slice and both identity morphisms on every empty suffix. -/
theorem bigJFixed_suffix_base_slices (H₀ : FppfSliceStack S) {F : StackOver S}
    (hC : IsSeparatedDMFiniteType (Base(H₀))) (hF : IsSeparatedDMFiniteType F)
    (prC : dmFiniteTypeProperStacks.IsProperStack (Base(H₀)))
    {n : ℕ} (B : Fin n → StackOver S)
    (a : Fin n → Hom (Base(H₀)) F) (b : ∀ i, Hom (B i) F)
    (hB : ∀ i, IsSeparatedDMFiniteType (B i))
    (prB : ∀ i, dmFiniteTypeProperStacks.IsProperStack (B i)) :
    let C := Base(H₀)
    let I := Σ k, Fin k → Fin n
    let M := fun i : I => (bigJFixedOrderedMatching (fun j => B (i.2 j))
      (fun j => a (i.2 j)) (fun j => b (i.2 j))).1
    ∃ (H : I → FppfSliceStack S) (e : ∀ i, Hom (Base(H i)) (M i))
      (r : ∀ i, Hom (M i) (Base(H i))),
      (∀ j : Fin 0 → Fin n, H ⟨0,j⟩ = H₀ ∧ HEq (e ⟨0,j⟩) (𝟙 C.toOver) ∧
        HEq (r ⟨0,j⟩) (𝟙 C.toOver)) ∧
      ∀ i, let X := H i
      let Y := M i
      let f := e i
      let ρ := r i
      ∃ (hY : IsSeparatedDMFiniteType Y) (hX : IsSeparatedDMFiniteType (Base(X))),
        dmFiniteTypeProperStacks.IsProperStack Y ∧ dmFiniteTypeProperStacks.IsProperStack (Base(X)) ∧
        f.left.IsFiberwiseEquiv ∧ IsProperMorphismDMStacks hX hY f ∧
        ∃ (hf : IsFlatMorphismDMStacks f.left) (hd : IsPureRelativeDimensionDMStacks f.left 0)
          (hρ : IsProperMorphismDMStacks hY hX ρ),
        ρ.left.IsFiberwiseEquiv ∧
        (∀ l V, chowProperPushforward ℂ l hY hX ρ hρ V =
          rationalChowReindex (Int.add_zero l) (rationalChowFlatPullback hX hY f hf 0 hd l V)) ∧
        (∀ {Z : Scheme.{0}} (g : StackInGroupoids.Hom Y.X (schemeStack Z)),
          ρ.left.vcomp (f.left.vcomp g) = g) ∧
        (∀ {Q A D : StackOver S} (t : Hom Q Y) (v : Hom Y A) (p : Hom Q A) (g : Hom A D),
          Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (t.left.vcomp v.left) p.left) →
          Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
            ((t.left.vcomp ρ.left).vcomp (f.left.vcomp (v.left.vcomp g.left))) (p.left.vcomp g.left))) ∧
        ∃ (U : Over (AlgSpace.ofScheme.obj S)) (π : Hom (Base(X)) (StackOver.ofAlgSpace U)),
          coarseModuliSpaceDMStack (Base(X)) hX.1 hX.2.1 hX.2.2 U.left π.left ∧
          ∃ d, IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) X X
            (trivialCoherentAction (yonedaGrp.obj Tgrp) X.val) (𝟙 _) d := by
  classical
  intro C I M
  have props (i : I) : IsSeparatedDMFiniteType (M i) ∧ dmFiniteTypeProperStacks.IsProperStack (M i) :=
    bigJFixed_tower_proper hC hF prC (fun j => B (i.2 j)) (fun j => a (i.2 j))
      (fun j => b (i.2 j)) (fun j => hB (i.2 j)) (fun j => prB (i.2 j))
  have present (i : I) : ∃ (X : FppfSliceStack S) (f : Hom (Base(X)) (M i))
      (ρ : Hom (M i) (Base(X))),
      (i.1 = 0 → X = H₀ ∧ HEq f (𝟙 C.toOver) ∧ HEq ρ (𝟙 C.toOver)) ∧
      f.left.IsFiberwiseEquiv ∧ ρ.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (ρ.left.vcomp f.left)
        (Pseudofunctor.StrongTrans.id (M i).X.toSchPseudofunctor)) ∧
      IsSeparatedDMFiniteType (Base(X)) ∧ dmFiniteTypeProperStacks.IsProperStack (Base(X)) := by
    by_cases hi : i.1 = 0
    · have hz : M i = C := by
        obtain ⟨k,j⟩ := i
        change k = 0 at hi
        subst k
        unfold M
        dsimp only
        rw [bigJFixedOrderedMatching_zero]
      rw [hz]
      exact ⟨H₀,𝟙 C.toOver,𝟙 C.toOver,fun _ => ⟨rfl,HEq.rfl,HEq.rfl⟩,
        StackInGroupoids.Hom.isFiberwiseEquiv_id C.X, StackInGroupoids.Hom.isFiberwiseEquiv_id C.X,
        ⟨Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (𝟙 C.X.toSchPseudofunctor)⟩,hC,prC⟩
    obtain ⟨X,f,he,hX,prX,-⟩ := bigJFixed_matching_slice (M i) (props i).1 (props i).2
    obtain ⟨ρ,hρ,c,_⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv f he
    exact ⟨X,f,ρ,fun h => (hi h).elim,he,hρ,c,hX,prX⟩
  choose H e r spec using present
  refine ⟨H,e,r,fun j => (spec ⟨0,j⟩).1 rfl,?_⟩
  intro i X Y f ρ
  obtain ⟨hY,prY⟩ := props i
  obtain ⟨-,he,eqv,⟨cell⟩,hX,prX⟩ := spec i
  obtain ⟨hp,hf,hd⟩ := equiv_isProper_flat_pureDimensionZero hX hY f he
  obtain ⟨hρ,-⟩ := equiv_isProper_flat_pureDimensionZero hY hX ρ eqv
  obtain ⟨U,π,_,_,hc⟩ := coarseModuliSpace_exists (Base(X)) hX.1 hX.2.1 hX.2.2
  refine ⟨hY,hX,prY,prX,he,hp,hf,hd,hρ,eqv,?_,?_,?_,U,π,hc,
    torsorQuotientCoconeDescent (𝟙 Tgrp) X X (trivialCoherentAction (yonedaGrp.obj Tgrp) X.val) (𝟙 _)⟩
  · intro l V
    apply (chowProperPushforward_bijective_of_fiberwiseEquiv hX hY f he l).1
    rw [chowProperPushforward_flatPullback_of_equiv hX hY f he hp hf hd]
    have eq := chowProperPushforward_comp_eq_of_iso hY hX hY ρ f (𝟙 Y.toOver) hρ hp
      (dmStackProperIdentity Y hY) ⟨cell⟩ l
    rw [(chowProperPushforward_id ℂ l hY).2] at eq
    exact DFunLike.congr_fun eq.symm V
  · intro Z g
    exact hom_schemeStack_eq_of_iso
      ((Bicategory.associator (B := SchPseudofunctor.{0}) ρ.left f.left g).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) cell g ≪≫
        Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g)
  · intro Q A D t v p g h
    obtain ⟨u⟩ := h
    let w := v.left.vcomp g.left
    let c := (Bicategory.associator (B := SchPseudofunctor.{0}) ρ.left f.left w).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) cell w ≪≫
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) w
    let t' : Q.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := t.left
    let g' : A.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor := g.left
    exact ⟨Bicategory.associator (B := SchPseudofunctor.{0}) t' ρ.left (f.left.vcomp (v.left.vcomp g')) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) t' c ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) t' v.left g').symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) u g'⟩

end HodgeAtoms
