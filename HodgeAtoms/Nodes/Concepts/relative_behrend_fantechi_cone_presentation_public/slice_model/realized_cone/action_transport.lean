module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.action_morphism_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.action_morphism_over_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.action_morphism_over_pullback
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.action_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.exists_action_of_fully_faithful
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Transport of a contracting action along an equivalence of stacks

A pointed contracting action on a stack over a base pulls back along an equivalence of total
stacks lying over an equivalence of bases, with the projection prescribed in advance.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Two strong transformations with the same components and the same naturality isomorphisms
are equal. -/
private theorem strongTrans_eq_of_heq {C : Type*} [Category C]
    {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (s t : F ⟶ G) (happ : ∀ T, s.app T = t.app T)
    (hnat : ∀ {T T' : LocallyDiscrete Cᵒᵖ} (f : T ⟶ T'),
      HEq (s.naturality f) (t.naturality f)) : s = t := by
  obtain ⟨app, nat, nn, ni, nc⟩ := s
  obtain ⟨app', nat', nn', ni', nc'⟩ := t
  obtain rfl : app = app' := funext happ
  have h : @nat = @nat' := by
    funext T T' f
    exact eq_of_heq (hnat f)
  subst h
  rfl

/-- The second projection of the morphism to a 2-fibre product given by two morphisms and a
2-cell is the second morphism, on the nose. -/
private theorem lift_vcomp_snd {C : Type*} [Category C]
    {F G H K : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (α : F ⟶ H) (β : G ⟶ H) (a : K ⟶ F) (b : K ⟶ G) (e : a ≫ α ≅ b ≫ β) :
    (TauCeti.Stack.twoFiberProduct.lift α β a b e).vcomp
      (TauCeti.Stack.twoFiberProduct.snd α β) = b := by
  refine strongTrans_eq_of_heq _ _ (fun T => rfl) (fun {T T'} f => heq_of_eq ?_)
  apply Iso.ext
  ext k
  change (𝟙 _ ≫ (b.naturality f).hom.toNatTrans.app k ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) =
    (b.naturality f).hom.toNatTrans.app k
  simp

/-- If the first morphism and the base morphism are fibrewise equivalences, so is the induced
morphism to the 2-fibre product. -/
private theorem isEquivalence_lift_app {C : Type*} [Category C]
    {F G H K : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (α : F ⟶ H) (β : G ⟶ H) (a : K ⟶ F) (b : K ⟶ G) (e : a ≫ α ≅ b ≫ β)
    (T : LocallyDiscrete Cᵒᵖ) (ha : (a.app T).toFunctor.IsEquivalence)
    (hβ : (β.app T).toFunctor.IsEquivalence) :
    ((TauCeti.Stack.twoFiberProduct.lift α β a b e).app T).toFunctor.IsEquivalence := by
  have := ha
  have := hβ
  have := TauCeti.Stack.twoFiberProduct.isEquivalence_fst_app α β T
  have : (((TauCeti.Stack.twoFiberProduct.lift α β a b e).app T).toFunctor ⋙
      ((TauCeti.Stack.twoFiberProduct.fst α β).app T).toFunctor).IsEquivalence := ha
  exact Functor.isEquivalence_of_comp_right _
    ((TauCeti.Stack.twoFiberProduct.fst α β).app T).toFunctor

/-- A pointed contracting action pulls back along a fibrewise equivalence, with a prescribed
equal form of the projection; the equivalence is then a morphism of actions over the base. -/
private theorem exists_action_of_isEquivalence {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    (p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (inc : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hinc : ∀ T, (inc.app T).toFunctor.IsEquivalence)
    (A : Cones.PointedContractingA1Action X Z π p) :
    ∀ πY : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor, inc.vcomp π = πY →
      ∃ (B : Cones.PointedContractingA1Action X Y πY p) (E : Cones.EquivariantMorphism B A)
        (G : Cones.ActionMorphismOver A (𝟙 X.toSchPseudofunctor) B),
        E.φ = inc ∧ G.q = inc := by
  rintro _ rfl
  have := hinc
  obtain ⟨B, E, hE, hover, hzero, hact⟩ := Cones.exists_action_of_fullyFaithful p π inc
    (fun T => Functor.FullyFaithful.ofFullyFaithful _) A
    (fun T x => Functor.EssSurj.mem_essImage _ _) (fun T s w => Functor.EssSurj.mem_essImage _ _)
  obtain ⟨φ, ov, zm, am, e₁, e₂, e₃, e₄⟩ := E
  dsimp only at hE
  subst hE
  have hov : ∀ (T : Scheme.{u}) (w : Y.toSchPseudofunctor.obj ⟨op T⟩),
      (ov.hom.as.app ⟨op T⟩).toNatTrans.app w = 𝟙 _ := fun T w => by
    rw [show ov = Iso.refl _ from hover]
    rfl
  obtain ⟨G, hG, -⟩ := Cones.EquivariantMorphism.exists_actionMorphismOver
    (E := ⟨φ, ov, zm, am, e₁, e₂, e₃, e₄⟩) (A := A) (B := B)
    (fun T y => by
      refine Eq.trans ?_ ((congrArg (· ≫ _) (hov T _)).trans (Category.id_comp _)).symm
      refine Eq.trans ?_ (hzero T y).symm
      exact congrArg (· ≫ _) (congrArg _ (Category.id_comp _).symm))
    (fun T s w => by
      refine Eq.trans ?_ ((congrArg (· ≫ _) (hov T _)).trans (Category.id_comp _)).symm
      refine Eq.trans ?_ (hact T s w).symm
      exact congrArg (· ≫ _) (congrArg _ (Category.id_comp _).symm))
  exact ⟨B, ⟨φ, ov, zm, am, e₁, e₂, e₃, e₄⟩, G, rfl, hG⟩

/-- Let `w : W ⟶ E` be a fibrewise equivalence of stacks lying over a fibrewise equivalence
`g : X ⟶ M` of bases, by a 2-cell between the two composites `W ⟶ M`. Every pointed
contracting action on `E` over `M` gives one on `W` over `X`, with the given projection
`pW : W ⟶ X`, an equivariant morphism from it to the base change of the action along `g`, whose
first component is `w`, and a morphism of actions over `g` given by `w`. -/
theorem exists_action_transport {S : Scheme.{u}} {X M W E : StackInGroupoids.{u}}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {pM : M.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (g : X.toSchPseudofunctor ⟶ M.toSchPseudofunctor) (overBase : g ≫ pM ≅ pX)
    (hg : ∀ T, (g.app T).toFunctor.IsEquivalence)
    (πE : E.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (A : Cones.PointedContractingA1Action M E πE pM)
    (pW : W.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (w : W.toSchPseudofunctor ⟶ E.toSchPseudofunctor)
    (hw : ∀ T, (w.app T).toFunctor.IsEquivalence)
    (cell : w ≫ πE ≅ pW ≫ g) :
    ∃ (B : Cones.PointedContractingA1Action X W pW pX)
      (graded : @Cones.EquivariantMorphism S X W (twoFibreProductStack πE g) pW
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πE g) pX B (A.pullback g pX overBase))
      (G : Cones.ActionMorphismOver A g B),
      Nonempty (graded.φ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πE g ≅ w) ∧
        Nonempty (G.q ≅ w) := by
  obtain ⟨B, graded, G, hφ, hG⟩ := exists_action_of_isEquivalence
    (Z := twoFibreProductStack πE g) pX
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πE g)
    (TauCeti.Stack.twoFiberProduct.lift πE g w pW cell)
    (fun T => isEquivalence_lift_app πE g w pW cell T (hw T) (hg T))
    (A.pullback g pX overBase) pW (lift_vcomp_snd πE g w pW cell)
  obtain ⟨P, hP, -⟩ := A.exists_actionMorphismOver_pullback g pX overBase
  obtain ⟨R, hR, -⟩ := P.exists_comp G
  obtain ⟨R', hR', -⟩ := R.exists_of_iso (λ_ g)
  refine ⟨B, graded, R', ?_, ?_⟩
  · rw [hφ]
    exact ⟨TauCeti.Stack.twoFiberProduct.liftCompFst πE g w pW cell⟩
  · rw [hR', hR, hG, hP]
    exact ⟨TauCeti.Stack.twoFiberProduct.liftCompFst πE g w pW cell⟩

end HodgeAtoms.Stack
