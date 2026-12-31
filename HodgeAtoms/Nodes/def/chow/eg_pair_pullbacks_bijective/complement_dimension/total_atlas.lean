module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.stable_range_etale
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.two_fiber_over_equiv
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_stack_cartesian_comparison_public.schemeStackCartesianComparison

/-! # Atlases of a stack that is a base change of a scheme

If a stack `V` over `M` is the base change of a scheme map `π : E ⟶ B` along `M ⟶ h_B`, then an
étale surjective atlas `h_U ⟶ M` gives the étale surjective atlas `h_{U ×_B E} ⟶ V`, and the
resulting map to `E` is the second projection.
-/

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite Limits
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Pasting law `P ×_Z (Z ×_D E) ≃ P ×_D E`, compatible with the projections to `E`. -/
theorem twoFiber_paste_overEquiv_snd {A M D E : SchPseudofunctor.{u}} (f : A ⟶ M) (g : M ⟶ D)
    (h : E ⟶ D) :
    ∃ F : TauCeti.Stack.twoFiberProduct.{u + 1, u} f
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g h) ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} (f ≫ g) h,
      (∀ X, (F.app X).toFunctor.IsEquivalence) ∧
      Nonempty (F ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f ≫ g) h ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g h) ≫
            TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g h) :=
  ⟨TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst g h f,
    fun X => TauCeti.Stack.twoFiberProduct.isEquivalence_pullbackRightPullbackFst_app g h f X,
    ⟨TauCeti.Stack.twoFiberProduct.liftCompSnd (f ≫ g) h _ _
      (TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFstSquareIso g h f)⟩⟩

/-- Base change of a representable morphism `p : P ⟶ Z` along `Z ×_D E ⟶ Z`, with source any `Q`
equivalent to `P ×_D E`: the resulting `q : Q ⟶ Z ×_D E` has every property of `p`, and its
projection to `E` is that of `P ×_D E`. -/
theorem representable_baseChange_snd {P Z D E Q Q' : SchPseudofunctor.{u}}
    (hP : IsGroupoidValued P) (p : P ⟶ Z) (m : Z ⟶ D) (k : E ⟶ D)
    (hZE : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} m k))
    (E₁ : Bicategory.Equivalence Q Q')
    (c : Q' ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} (p ≫ m) k)
    (hc : ∀ X, (c.app X).toFunctor.IsEquivalence) :
    ∃ q : Q ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} m k,
      (∀ Pr : BaseHomProperty.{u}, IsRepresentableWith Pr p → IsRepresentableWith Pr q) ∧
      Nonempty (q ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} m k ≅
        E₁.hom ≫ c ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (p ≫ m) k) := by
  obtain ⟨G, hG, ⟨cG⟩⟩ := overEquiv_symm (twoFiber_paste_overEquiv_snd p m k)
  let r := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} m k
  let sn := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} m k
  let sw := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} p r
  let fr := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} r p
  let T := c ≫ G ≫ sw
  have hT : ∀ X, (T.app X).toFunctor.IsEquivalence := fun X => by
    have := hc X
    have := hG X
    have hGs : ((G ≫ sw).app X).toFunctor.IsEquivalence :=
      Functor.isEquivalence_trans (G.app X).toFunctor (sw.app X).toFunctor
    exact Functor.isEquivalence_trans (c.app X).toFunctor ((G ≫ sw).app X).toFunctor
  have := hT
  let ET := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence T
  have h1 : ∀ Pr : BaseHomProperty.{u}, IsRepresentableWith Pr p →
      IsRepresentableWith Pr (E₁.hom ≫ T ≫ fr) := fun Pr hp => by
    have h1 := twoFiberProductFst_isRepresentableWith_gen r p hZE hP hp
    have h2 := IsRepresentableWith.comp_equivalence ET h1
    rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom] at h2
    exact IsRepresentableWith.comp_equivalence E₁ h2
  have i1 : sw ≫ fr ≫ sn ≅ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p r ≫ sn :=
    (α_ sw fr sn).symm ≪≫
      whiskerRightIso (TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} p r) sn
  have i2 : (G ≫ sw) ≫ fr ≫ sn ≅ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (p ≫ m) k :=
    α_ G sw (fr ≫ sn) ≪≫ whiskerLeftIso G i1 ≪≫ cG
  have i3 : (T ≫ fr) ≫ sn ≅ c ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (p ≫ m) k :=
    α_ T fr sn ≪≫ α_ c (G ≫ sw) (fr ≫ sn) ≪≫ whiskerLeftIso c i2
  exact ⟨E₁.hom ≫ T ≫ fr, h1, ⟨α_ E₁.hom (T ≫ fr) sn ≪≫ whiskerLeftIso E₁.hom i3⟩⟩

/-- Two morphisms to `h_E` related by an invertible 2-cell have the same structure morphisms on
points. -/
theorem stackOver_str_eq_of_iso {X : StackInGroupoids.{u}} {E : Scheme.{u}}
    {τ σ : X.toSchPseudofunctor ⟶ (schemeStack E).toSchPseudofunctor} (θ : τ ≅ σ)
    {T : Scheme.{u}} (x : X.toSchPseudofunctor.obj ⟨op T⟩) :
    StackOver.str (⟨X, τ⟩ : StackOver E) x = StackOver.str (⟨X, σ⟩ : StackOver E) x :=
  hom_eq (yoneda.obj E) ((θ.hom.as.app ⟨op T⟩).toNatTrans.app x)

/-- Let `V` over `M` be the base change of a scheme map `π : E ⟶ B` along `ψ : M ⟶ h_B`. An étale
surjective atlas `h_U ⟶ M` gives a map `f : U ⟶ B` and an étale surjective atlas
`h_{U ×_B E} ⟶ V` whose map to `E` is the second projection. -/
theorem exists_atlas_over_total {M V : StackInGroupoids.{u}} {B E : Scheme.{u}}
    (ψ : M.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) (π : E ⟶ B)
    (p : V.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (τ : V.toSchPseudofunctor ⟶ (schemeStack E).toSchPseudofunctor)
    (θ : p ≫ ψ ≅ τ ≫ schemeStackMap π)
    (hL : ∀ c : Scheme.{u}ᵒᵖ, ((twoFibreProductLift.{u, u + 1} ψ (schemeStackMap π) p τ θ).app
      ⟨c⟩).toFunctor.IsEquivalence)
    {U : Scheme.{u}} (a : (schemeStack U).toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) a) :
    ∃ (f : U ⟶ B) (e : StackInGroupoids.Hom (schemeStack (pullback f π : Scheme.{u})) V),
      IsRepresentableWith (HoldsViaSome @Etale) e ∧
      IsRepresentableWith (HoldsViaSome @Surjective) e ∧
      StackOver.str (⟨V, τ⟩ : StackOver E)
        ((e.app ⟨op (pullback f π : Scheme.{u})⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete ((pullback f π : Scheme.{u}) ⟶ pullback f π)) from
            ⟨⟨𝟙 _⟩⟩)) = pullback.snd f π := by
  let f : U ⟶ B := (((a ≫ ψ).app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩).down.as
  have ht : a ≫ ψ = schemeStackMap f :=
    strongTrans_eq_of_pt (P := yoneda.obj B) fun T x => schemeStackHom_pt_eq (a ≫ ψ) T x.down.as
  obtain ⟨E₁, -, cE, -⟩ := schemeStackCartesianComparison f π (pullback.snd f π)
    (pullback.fst f π) (IsPullback.of_hasPullback f π)
  obtain ⟨F₁, hF₁, -, ⟨cF⟩⟩ := twoFiber_leftIso_overEquiv (eqToIso ht).symm (schemeStackMap π)
  obtain ⟨q, hq, ⟨cq⟩⟩ := representable_baseChange_snd (schemeStack U).isGroupoid a ψ
    (schemeStackMap π) (StackInGroupoids.twoFiberProduct ψ (schemeStackMap π)).isGroupoid E₁ F₁ hF₁
  obtain ⟨G, hG, ⟨cG⟩⟩ := overEquiv_symm
    ⟨twoFibreProductLift.{u, u + 1} ψ (schemeStackMap π) p τ θ, fun ⟨c⟩ => hL c,
      ⟨twoFibreProductLift_sndIso.{u, u + 1} ψ (schemeStackMap π) p τ θ⟩⟩
  obtain ⟨he, hs'⟩ := etale_surj_comp_equiv
    (Z₁ := StackInGroupoids.twoFiberProduct ψ (schemeStackMap π)) (Z₂ := V) q (hq _ ha) (hq _ hs) G
    ((StackInGroupoids.Hom.isFiberwiseEquiv_iff
      (X := StackInGroupoids.twoFiberProduct ψ (schemeStackMap π)) (Y := V) G).mpr
        fun T => hG ⟨op T⟩)
  let Θ : (q ≫ G) ≫ τ ≅ schemeStackMap (pullback.snd f π) :=
    α_ q G τ ≪≫ whiskerLeftIso q cG ≪≫ cq ≪≫ whiskerLeftIso E₁.hom cF ≪≫ cE
  refine ⟨f, q ≫ G, he, hs', ?_⟩
  exact (stackOver_str_eq_of_iso (X := schemeStack (pullback f π : Scheme.{u})) Θ
    (show ULift.{u + 1} (Discrete ((pullback f π : Scheme.{u}) ⟶ pullback f π)) from
      ⟨⟨𝟙 _⟩⟩)).trans (Category.id_comp (pullback.snd f π))

end HodgeAtoms.Stack
