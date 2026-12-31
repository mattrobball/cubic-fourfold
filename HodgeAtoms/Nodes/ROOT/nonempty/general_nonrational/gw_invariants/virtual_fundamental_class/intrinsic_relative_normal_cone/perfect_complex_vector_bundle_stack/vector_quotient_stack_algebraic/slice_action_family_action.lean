module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalActionScalarCoordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalActionScalarCoordinate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_total_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

/-- The line coordinate of an object of the action domain is compatible with every arrow. -/
theorem normalActionScalarCoordinate_appTop {B : Scheme.{0}} {X N : StackInGroupoids.{0}}
    (π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (p : X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor)
    {d' d : (actionDomain X N π p).CoGrothendieck} (k : d' ⟶ d) :
    k.base.appTop (normalActionScalarCoordinate π p d) =
      normalActionScalarCoordinate π p d' := by
  have e : d'.fiber.fst.fst.down.as = k.base ≫ d.fiber.fst.fst.down.as :=
    Discrete.eq_of_hom k.fiber.fst.fst
  rw [normalActionScalarCoordinate_eq, normalActionScalarCoordinate_eq, e]
  rfl

/-- A scalar family on the total category of a stack over `B` comes from a map of stacks out of
the action domain. -/
theorem exists_action_of_scalarFamily
    {B S : Scheme.{0}} (h : B ⟶ S) (Z : StackInGroupoids.{0})
    (πZ : StackInGroupoids.Hom Z (schemeStack B))
    (m : ∀ z : Z.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) →
      Z.toSchPseudofunctor.obj ⟨op z.base⟩)
    (M : ∀ {z' z : Z.toSchPseudofunctor.CoGrothendieck} (k : z' ⟶ z) (s : Γ(z.base, ⊤))
      (s' : Γ(z'.base, ⊤)), k.base.appTop s = s' →
      ((⟨z'.base, m z' s'⟩ : Z.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨z.base, m z s⟩))
    (M_base : ∀ {z' z : Z.toSchPseudofunctor.CoGrothendieck} (k : z' ⟶ z) (s s') (hs),
      (M k s s' hs).base = k.base)
    (M_id : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (s) (hs), M (𝟙 z) s s hs = 𝟙 _)
    (M_comp : ∀ {z'' z' z : Z.toSchPseudofunctor.CoGrothendieck} (k : z'' ⟶ z') (l : z' ⟶ z)
      (s : Γ(z.base, ⊤)) (s' : Γ(z'.base, ⊤)) (s'' : Γ(z''.base, ⊤))
      (h1 : k.base.appTop s' = s'') (h2 : l.base.appTop s = s')
      (h3 : (k ≫ l).base.appTop s = s''),
      M (k ≫ l) s s'' h3 = M k s' s'' h1 ≫ M l s s' h2) :
    ∃ (α : actionDomain (schemeStack B) Z πZ (schemeStackMap h) ⟶ Z.toSchPseudofunctor)
      (η : ∀ d : (actionDomain (schemeStack B) Z πZ (schemeStackMap h)).CoGrothendieck,
        (α.app ⟨op d.base⟩).toFunctor.obj d.fiber ≅
          m ((CategoryTheory.Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
              (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
                (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ)).obj d)
            (normalActionScalarCoordinate πZ (schemeStackMap h) d)),
      ∀ {d' d : (actionDomain (schemeStack B) Z πZ (schemeStackMap h)).CoGrothendieck}
        (k : d' ⟶ d) (hk),
        (CategoryTheory.Pseudofunctor.CoGrothendieck.map α).map k ≫
            (ι Z.toSchPseudofunctor d.base).map (η d).hom =
          (ι Z.toSchPseudofunctor d'.base).map (η d').hom ≫
            M ((CategoryTheory.Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
              (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
                (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ)).map k)
              (normalActionScalarCoordinate πZ (schemeStackMap h) d)
              (normalActionScalarCoordinate πZ (schemeStackMap h) d') hk := by
  let πX := schemeStackMap h
  let F := actionDomain (schemeStack B) Z πZ πX
  let G := Z.toSchPseudofunctor
  let sndD := TauCeti.Stack.twoFiberProduct.snd.{1, 0}
    (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) πX) πZ
  let c := fun d : F.CoGrothendieck => normalActionScalarCoordinate πZ πX d
  have hG : ∀ T : Scheme.{0}, IsGroupoid (G.obj ⟨op T⟩) := fun T => Z.isGroupoid T
  have hbase : ∀ {R T : Scheme.{0}} (f : R ⟶ T) {x : G.obj ⟨op R⟩} {y : G.obj ⟨op T⟩}
      (φ : (⟨R, x⟩ : G.CoGrothendieck) ⟶ ⟨T, y⟩), φ.base = f →
      ∃ χ : x ⟶ (G.map f.op.toLoc).toFunctor.obj y, (ι G R).map χ ≫ cartesianLift y f = φ := by
    intro R T f x y φ e
    obtain ⟨b, χ⟩ := φ
    change b = f at e
    subst e
    exact ⟨χ, ι_map_comp_cartesianLift _ _⟩
  have hck : ∀ {d' d : F.CoGrothendieck} (k : d' ⟶ d), k.base.appTop (c d) = c d' :=
    fun k => normalActionScalarCoordinate_appTop πZ πX k
  -- the action, from the family on the total category
  let sndT := CategoryTheory.Pseudofunctor.CoGrothendieck.map sndD
  have hsb : ∀ {d' d : F.CoGrothendieck} (k : d' ⟶ d), (sndT.map k).base = k.base :=
    fun _ => rfl
  have hχ : ∀ {d' d : F.CoGrothendieck} (k : d' ⟶ d),
      ∃ χ : m (sndT.obj d') (c d') ⟶ (G.map k.base.op.toLoc).toFunctor.obj (m (sndT.obj d) (c d)),
        (ι G d'.base).map χ ≫ cartesianLift (m (sndT.obj d) (c d)) k.base =
          M (sndT.map k) (c d) (c d') (hck k) :=
    fun k => hbase k.base _ (M_base _ _ _ _)
  let χ : ∀ {d' d : F.CoGrothendieck} (k : d' ⟶ d),
      m (sndT.obj d') (c d') ⟶ (G.map k.base.op.toLoc).toFunctor.obj (m (sndT.obj d) (c d)) :=
    fun k => Classical.choose (hχ k)
  have χspec : ∀ {d' d : F.CoGrothendieck} (k : d' ⟶ d),
      (ι G d'.base).map (χ k) ≫ cartesianLift (m (sndT.obj d) (c d)) k.base =
        M (sndT.map k) (c d) (c d') (hck k) := fun k => Classical.choose_spec (hχ k)
  have hmk : ∀ {d' d : F.CoGrothendieck} (k : d' ⟶ d),
      (show (⟨d'.base, m (sndT.obj d') (c d')⟩ : G.CoGrothendieck) ⟶
          ⟨d.base, m (sndT.obj d) (c d)⟩ from
        CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.mk (F := G)
          (X := ⟨d'.base, m (sndT.obj d') (c d')⟩) (Y := ⟨d.base, m (sndT.obj d) (c d)⟩)
          k.base (χ k)) = M (sndT.map k) (c d) (c d') (hck k) := by
    intro d' d k
    exact (ι_map_comp_cartesianLift (G := G) k.base (χ k)).symm.trans (χspec k)
  have hMc : ∀ {z' z : G.CoGrothendieck} {k l : z' ⟶ z} (s : Γ(z.base, ⊤)) (s' : Γ(z'.base, ⊤))
      (hk : k.base.appTop s = s') (hl : l.base.appTop s = s'), k = l → M k s s' hk = M l s s' hl := by
    intro z' z k l s s' hk hl e
    subst e
    rfl
  obtain ⟨α, ηf, hη⟩ := exists_strongTrans_of_total F G
    (fun d => m (sndT.obj d) (c d)) (fun k => χ k)
    (fun d => by
      refine (hmk (𝟙 d)).trans ?_
      refine (hMc (l := 𝟙 (sndT.obj d)) _ _ _ ?_ (sndT.map_id d)).trans (M_id _ _ ?_)
      · exact (congrArg (fun k => k.base.appTop (c d)) (sndT.map_id d)).symm.trans (hck (𝟙 d))
      · exact (congrArg (fun k => k.base.appTop (c d)) (sndT.map_id d)).symm.trans (hck (𝟙 d)))
    (fun {d d' d''} k l => by
      refine (hmk (k ≫ l)).trans ?_
      have h3 : (sndT.map k ≫ sndT.map l).base.appTop (c d'') = c d :=
        (congrArg (fun q => q.base.appTop (c d'')) (sndT.map_comp k l)).symm.trans (hck (k ≫ l))
      refine (hMc (l := sndT.map k ≫ sndT.map l) _ _ _ h3 (sndT.map_comp k l)).trans ?_
      refine (M_comp (sndT.map k) (sndT.map l) (c d'') (c d') (c d) (hck k) (hck l) h3).trans ?_
      exact congrArg₂ (fun p q => p ≫ q) (hmk k).symm (hmk l).symm)
  have hη' : ∀ {d' d : F.CoGrothendieck} (k : d' ⟶ d),
      (CategoryTheory.Pseudofunctor.CoGrothendieck.map α).map k ≫ (ι G d.base).map (ηf d.base d.fiber).hom =
        (ι G d'.base).map (ηf d'.base d'.fiber).hom ≫ M (sndT.map k) (c d) (c d') (hck k) :=
    fun k => (hη k).trans (congrArg (fun q => _ ≫ q) (hmk k))
  exact ⟨α, fun d => ηf d.base d.fiber, fun k _ => hη' k⟩

end HodgeAtoms.Stack
