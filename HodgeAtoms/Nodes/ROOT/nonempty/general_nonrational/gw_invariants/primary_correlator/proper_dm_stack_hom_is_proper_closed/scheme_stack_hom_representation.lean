module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Every morphism between scheme stacks is induced by a unique morphism of schemes. -/
@[blueprint "scheme_stack_hom_representation"]
theorem schemeStackHom_representation {T B : Scheme.{u}}
    (s : StackInGroupoids.Hom (schemeStack T) (schemeStack B)) :
    ∃ f : T ⟶ B, s = HodgeAtoms.schemeStackMap f ∧
      ∀ g : T ⟶ B, s = HodgeAtoms.schemeStackMap g → g = f := by
  -- The identity of `T`, as an object of the fibre of `h_T` over `T`.
  let idT : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ :=
    show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩
  -- Yoneda: the scheme morphism is the point underlying the image of that identity.
  let f : T ⟶ B := pt (yoneda.obj B) (T := T) ((s.app ⟨op T⟩).toFunctor.obj idT)
  have hAct {S : Scheme.{u}} (k : S ⟶ T) :
      pt (yoneda.obj B) (T := S) ((s.app ⟨op S⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨k⟩⟩)) = k ≫ f := by
    have h := hom_eq (yoneda.obj B) (T := S)
      ((s.naturality k.op.toLoc).hom.toNatTrans.app idT)
    change pt (yoneda.obj B) (T := S) ((s.app ⟨op S⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨k ≫ 𝟙 T⟩⟩)) = k ≫ f at h
    simpa only [Category.comp_id] using h
  have hYoneda (g : T ⟶ B) {S : Scheme.{u}} (k : S ⟶ T) :
      pt (yoneda.obj B) (T := S)
        (((HodgeAtoms.schemeStackMap g).app ⟨op S⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨k⟩⟩)) = k ≫ g := by
    rfl
  have hThin (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x y : (schemeStack B).toSchPseudofunctor.obj V) : Subsingleton (x ⟶ y) :=
    inferInstanceAs (Subsingleton (
      (show ULift (Discrete _) from x).down ⟶ (show ULift (Discrete _) from y).down))
  let θ : StackInGroupoids.Hom (schemeStack T) (schemeStack B) :=
    HodgeAtoms.schemeStackMap f
  have happ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) : s.app V = θ.app V := by
    apply CategoryTheory.Cat.Hom.ext
    refine CategoryTheory.Functor.ext ?hobj ?hmap
    case hobj =>
      intro x
      apply ULift.ext
      apply Discrete.ext
      have hx : (show ULift.{u + 1} (Discrete _) from ⟨⟨x.down.as⟩⟩) = x := by
        apply ULift.ext
        exact Discrete.mk_as x.down
      have hs := hAct (S := V.as.unop) x.down.as
      have hm := hYoneda f (S := V.as.unop) x.down.as
      rw [hx] at hs hm
      exact hs.trans hm.symm
    case hmap =>
      intro x y φ
      exact (hThin V _ _).elim _ _
  have hsEq : s = θ := by
    obtain ⟨app, nat, _, _, _⟩ := s
    obtain ⟨app', nat', _, _, _⟩ := θ
    obtain rfl : app = app' := funext happ
    have : @nat = @nat' := by
      funext a b φ
      ext x
      exact (hThin b _ _).elim _ _
    subst this
    rfl
  refine ⟨f, hsEq, ?_⟩
  intro g hg
  have himg := hYoneda g (𝟙 T)
  rw [← hg] at himg
  change f = 𝟙 T ≫ g at himg
  simpa using himg.symm

end HodgeAtoms.Stack
