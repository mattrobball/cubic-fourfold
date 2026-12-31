module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.lift_module
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Sections of a lifted module along a one-sided inverse

Let `G : D ⥤ C` and `F : C ⥤ D` be functors with `F ⋙ G` isomorphic to the identity of `C`. The
module on `D` with the lifted sections of `N` over `G Z` as sections over `Z` has the sections of
`N` over `x` as its sections over `F x`.
-/

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w r r' v v' u u' t

/-- An additive bijection which is linear along a bijective ring map in the other direction carries
a basis to a basis. -/
theorem exists_basis_of_semilinear {A : Type*} {A' : Type*} [Ring A] [Ring A'] {M : Type*}
    {M' : Type*} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A' M'] (θ : A' →+* A)
    (hθ : Function.Bijective θ) (l : M ≃+ M') (hl : ∀ (a : A') (m : M), l (θ a • m) = a • l m)
    {n : ℕ} (b : Module.Basis (Fin n) A M) :
    ∃ b' : Module.Basis (Fin n) A' M', ∀ k, b' k = l (b k) := by
  let f : (Fin n → A') →ₗ[A'] M' :=
    { toFun := fun c => l (b.equivFun.symm fun k => θ (c k))
      map_add' := fun c c' => by
        rw [← map_add, ← map_add]
        exact congrArg (fun z => l (b.equivFun.symm z)) (funext fun k => map_add θ _ _)
      map_smul' := fun a c => by
        rw [RingHom.id_apply, ← hl, ← map_smul]
        exact congrArg (fun z => l (b.equivFun.symm z)) (funext fun k => map_mul θ _ _) }
  have hf : Function.Bijective f :=
    l.bijective.comp (b.equivFun.symm.bijective.comp
      ⟨fun c c' h => funext fun k => hθ.1 (congrFun h k), fun c => by
        choose c' hc' using fun k => hθ.2 (c k)
        exact ⟨c', funext hc'⟩⟩)
  refine ⟨Module.Basis.ofEquivFun (LinearEquiv.ofBijective f hf).symm, fun k => ?_⟩
  rw [Module.Basis.coe_ofEquivFun]
  change l (b.equivFun.symm fun j => θ ((Pi.single k (1 : A') : Fin n → A') j)) = l (b k)
  refine congrArg l ?_
  have hk : b.equivFun.symm (Pi.single k 1) = b k := by
    rw [Module.Basis.equivFun_symm_apply]
    simp [Pi.single_apply]
  rw [← hk]
  refine congrArg b.equivFun.symm (funext fun j => ?_)
  rcases eq_or_ne j k with rfl | h
  · simp
  · simp [Pi.single_eq_of_ne h]

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}
  {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D} {T : Sheaf K RingCat.{r'}}
  (G : D ⥤ C) [G.IsContinuous K J]
  (θ : ∀ Z : D, T.obj.obj (op Z) →+* R.obj.obj (op (G.obj Z)))
  (hθ : ∀ {Z Z' : D} (g : Z' ⟶ Z) (a : T.obj.obj (op Z)),
    θ Z' (T.obj.map g.op a) = R.obj.map (G.map g).op (θ Z a))

/-- The sections of `N` over `x` are the sections of the lifted module over `F x`, compatibly with
restriction, maps of modules and scalars; and sections of `N` over `x` which restrict to a basis over
every object above `x` give sections over `F x` which restrict to a basis over every object above
`F x`. -/
theorem exists_liftModule_sections (F : C ⥤ D) (e : F ⋙ G ≅ 𝟭 C) :
    ∃ l : ∀ (N : SheafOfModules.{w} R) (x : C),
        N.val.obj (op x) ≃+ (liftModule.{w, r, r', v, v', u, u', t} G θ hθ N).val.obj (op (F.obj x)),
      (∀ (N : SheafOfModules.{w} R) {x x' : C} (g : x' ⟶ x) (m : N.val.obj (op x)),
        (liftModule.{w, r, r', v, v', u, u', t} G θ hθ N).val.map (F.map g).op (l N x m) =
          l N x' (N.val.map g.op m)) ∧
      (∀ {N N' : SheafOfModules.{w} R} (f : N ⟶ N') (x : C) (m : N.val.obj (op x)),
        (liftModuleMap.{w, r, r', v, v', u, u', t} G θ hθ f).val.app (op (F.obj x)) (l N x m) =
          l N' x (f.val.app (op x) m)) ∧
      (∀ (N : SheafOfModules.{w} R) (x : C) (a : R.obj.obj (op x)) (a' : T.obj.obj (op (F.obj x)))
        (_ : θ (F.obj x) a' = R.obj.map (e.hom.app x).op a) (m : N.val.obj (op x)),
        l N x (a • m) = a' • l N x m) ∧
      ∀ (_ : ∀ Z, Function.Bijective (θ Z)) (N : SheafOfModules.{w} R) (x : C) (n : ℕ)
        (s : Fin n → N.val.obj (op x))
        (_ : ∀ (y : C) (φ : y ⟶ x), ∃ b : Module.Basis (Fin n) (R.obj.obj (op y)) (N.val.obj (op y)),
          ∀ k, b k = N.val.map φ.op (s k)) (Z : D) (g : Z ⟶ F.obj x),
        ∃ b : Module.Basis (Fin n) (T.obj.obj (op Z))
            ((liftModule.{w, r, r', v, v', u, u', t} G θ hθ N).val.obj (op Z)),
          ∀ k, b k = (liftModule.{w, r, r', v, v', u, u', t} G θ hθ N).val.map g.op
            (l N x (s k)) := by
  let k : ∀ (N : SheafOfModules.{w} R) (x : C),
      N.val.obj (op x) ≃+ N.val.obj (op (G.obj (F.obj x))) := fun N x =>
    (N.val.presheaf.mapIso (e.app x).op).addCommGroupIsoToAddEquiv
  have h1 : ∀ (N : SheafOfModules.{w} R) {A B E : C} (f : A ⟶ B) (f' : B ⟶ E)
      (m : N.val.obj (op E)), N.val.map (f ≫ f').op m = N.val.map f.op (N.val.map f'.op m) :=
    fun N _ _ _ f f' m => congrArg (fun z => z m) (N.val.presheaf.map_comp f'.op f.op)
  refine ⟨fun N x => (k N x).trans (liftModuleSection G θ hθ N (F.obj x)), ?_, ?_, ?_, ?_⟩
  · intro N x x' g m
    refine (liftModuleSection_map G θ hθ N (F.map g) (k N x m)).trans ?_
    refine congrArg (liftModuleSection G θ hθ N (F.obj x')) ?_
    have hg : G.map (F.map g) ≫ e.hom.app x = e.hom.app x' ≫ g := e.hom.naturality g
    exact (h1 N (G.map (F.map g)) (e.hom.app x) m).symm.trans
      ((congrArg (fun q : G.obj (F.obj x') ⟶ x => N.val.map q.op m) hg).trans
        (h1 N (e.hom.app x') g m))
  · intro N N' f x m
    refine (liftModuleMap_section G θ hθ f (F.obj x) (k N x m)).trans ?_
    exact congrArg (liftModuleSection G θ hθ N' (F.obj x))
      (PresheafOfModules.naturality_apply f.val (e.hom.app x).op m)
  · intro N x a a' h m
    refine Eq.trans ?_ (liftModuleSection_smul G θ hθ N (F.obj x) a' (k N x m))
    refine congrArg (liftModuleSection G θ hθ N (F.obj x)) ?_
    rw [h]
    exact PresheafOfModules.map_smul N.val (e.hom.app x).op a m
  · intro hbij N x n s hs Z g
    obtain ⟨b, hb⟩ := hs (G.obj Z) (G.map g ≫ e.hom.app x)
    obtain ⟨b', hb'⟩ := exists_basis_of_semilinear (θ Z) (hbij Z) (liftModuleSection G θ hθ N Z)
      (fun a m => liftModuleSection_smul G θ hθ N Z a m) b
    refine ⟨b', fun k => (hb' k).trans ?_⟩
    refine Eq.trans ?_ (liftModuleSection_map G θ hθ N g (N.val.map (e.hom.app x).op (s k))).symm
    refine congrArg (liftModuleSection G θ hθ N Z) ((hb k).trans ?_)
    exact h1 N (G.map g) (e.hom.app x) (s k)

end HodgeAtoms.Stack
