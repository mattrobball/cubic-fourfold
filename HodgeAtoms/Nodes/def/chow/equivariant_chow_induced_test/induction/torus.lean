module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test
import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_restrict_group
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.unit
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.torsor_dm
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.change.atlas.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeEval

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r s : ℕ}

local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))

/-- Morphisms of stacks over the base compose. -/
private theorem exists_comp {S : Scheme.{u}} {X Y Z : StackOver S} (a : StackOver.Hom X Y)
    (b : StackOver.Hom Y Z) : ∃ c : StackOver.Hom X Z, c.left = a.left.vcomp b.left :=
  ⟨(show StackOver.toOver X ⟶ StackOver.toOver Y from a) ≫
    (show StackOver.toOver Y ⟶ StackOver.toOver Z from b), rfl⟩

/-- Moving an equivalence across a square. -/
private theorem square_transpose {B : Type*} [Bicategory B] {a b c d m : B} (f : a ⟶ b)
    (t : b ⟶ c) (g : a ⟶ d) (h : d ⟶ c) (t' : c ⟶ b) (q : b ⟶ m) (n : f ≫ t ≅ g ≫ h)
    (e : t ≫ t' ≅ 𝟙 _) : Nonempty (f ≫ q ≅ g ≫ h ≫ t' ≫ q) :=
  ⟨Bicategory.whiskerLeftIso f ((λ_ q).symm ≪≫ Bicategory.whiskerRightIso e.symm q ≪≫
    α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso n _ ≪≫ α_ _ _ _⟩

/-- Induction along a homomorphism of split tori: an `H`-stack whose quotient is a separated
finite-type Deligne--Mumford stack has an induced `T`-stack with the same quotient. -/
theorem exists_torusInduction (ρ : Torus s ⟶ Torus r) (E : AffineEquivariantDMStack k s)
    (M : StackOver (Spec (CommRingCat.of k)))
    (q : StackOver.Hom (stackActionQuotient (Torus s) E.stack E.action) M)
    (hM : IsSeparatedDMFiniteType M)
    (hq : ∀ x : Scheme.{u}ᵒᵖ, (q.left.app ⟨x⟩).toFunctor.IsEquivalence) :
    ∃ (W : AffineEquivariantDMStack k r)
      (i : E.action.action ⟶ (W.restrictGroup ρ).action.action)
      (e : StackOver.Hom (stackActionQuotient (Torus r) W.stack W.action) M),
      IsTorusInductionUnit ρ E W i ∧
      (∀ x : Scheme.{u}ᵒᵖ, (e.left.app ⟨x⟩).toFunctor.IsEquivalence) ∧
      ∃ c : Pseudofunctor.StrongTrans.Modification
        ((stackActionQuotientAtlasMap (Torus s) E.stack E.action).left.vcomp q.left)
        ((coherentActionUnderlyingMap (Torus s) E.stack E.action
          (W.restrictGroup ρ).stack (W.restrictGroup ρ).action i).left.vcomp
            ((stackActionQuotientAtlasMap (Torus r) W.stack W.action).left.vcomp e.left)),
        ∀ x, IsIso (c.app x) := by
  let N := stackActionQuotientSliceStack (Torus s) E.stack E.action
  obtain ⟨cE, -⟩ := exists_identityEvaluationCocone_concrete (Torus s) E.stack E.action
  obtain ⟨W₀, C, p, i, -, hi⟩ := exists_induced_quotientEquiv ρ E.stack N E.action
    (trivialCoherentAction (yonedaGrp.obj (Torus r)) N.val)
    (cE ≫ eqToHom (congrArg CoherentGroupPresheafAction.action
      (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ) N.val)).symm)
  obtain ⟨c, hc⟩ := exists_identityEvaluationCocone_concrete (Torus r) W₀ C
  obtain ⟨t, ht⟩ := exists_comp
    (stackActionQuotientMap (Torus s) E.stack W₀ E.action (C.restrictGroup (yonedaGrp.map ρ)) i)
    (stackActionQuotientChangeGroupMap (Torus r) ρ W₀ C c)
  have h1 : t.left.IsFiberwiseEquiv := by
    rw [ht]
    exact hi.isFiberwiseEquiv c hc
  obtain ⟨t', ht', -, ⟨z⟩⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv t h1
  obtain ⟨e, he⟩ := exists_comp t' q
  have h2 : ∀ x : Scheme.{u}ᵒᵖ, (e.left.app ⟨x⟩).toFunctor.IsEquivalence := by
    have h3 : e.left.IsFiberwiseEquiv := by
      rw [he]
      exact ht'.comp ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun T => hq (op T))
    exact fun x => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp h3 x.unop
  let W : AffineEquivariantDMStack k r :=
    ⟨W₀, C, isSeparatedDMFiniteType_of_torusQuotient W₀ C M hM e h2⟩
  refine ⟨W, i, e, InducesQuotientEquiv.isTorusInductionUnit ρ E W i hi, h2, ?_⟩
  obtain ⟨n⟩ := changeGroupMap_atlas_naturality ρ E.stack W₀ E.action C i c hc
  obtain ⟨y⟩ := square_transpose (B := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (stackActionQuotientAtlasMap (Torus s) E.stack E.action).left t.left
    (coherentActionUnderlyingMap (Torus s) E.stack E.action W₀
      (C.restrictGroup (yonedaGrp.map ρ)) i).left
    (stackActionQuotientAtlasMap (Torus r) W₀ C).left t'.left q.left
    (by
      rw [ht]
      exact n) z
  rw [he]
  exact ⟨y.hom.as, fun x => ⟨y.inv.as.app x, congrArg (fun m => m.as.app x) y.hom_inv_id,
    congrArg (fun m => m.as.app x) y.inv_hom_id⟩⟩

end HodgeAtoms.Stack
