module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.Sites.Descent.IsStack.SieveDescentDatum
import StacksFrontier.CategoryTheory.Sites.Descent.IsStack.FiberIso
import StacksFrontier.CategoryTheory.Sites.Descent.IsStack.PullbackFiberHom
import StacksFrontier.CategoryTheory.Sites.Descent.IsStack.PullbackFiberComp

public section

open CategoryTheory Stacks.CategoryTheory.Functor

namespace HodgeAtoms.HilbertGraph

universe v₁ v₂ u₁ u₂

/-- In a fibred category in which every descent datum relative to a sieve `R` is effective, a
compatible system of cartesian morphisms between objects indexed by the arrows of `R` has a
cartesian cocone to one object over the target of the sieve. -/
@[blueprint "cartesian_cocone_of_effective_descent"]
theorem exists_cartesian_cocone_of_forall_isEffective
    {S : Type u₁} [Category.{v₁} S] {P : Type u₂} [Category.{v₂} P] (p : P ⥤ S) [p.IsFibered]
    {U : S} (R : Sieve U) (heff : ∀ D : SieveDescentDatum p R, D.IsEffective)
    (obj : ∀ ⦃V : S⦄ (f : V ⟶ U), R f → p.Fiber V)
    (t : ∀ ⦃V W : S⦄ ⦃f : V ⟶ U⦄ ⦃g : W ⟶ U⦄ (hf : R f) (hg : R g) (w : W ⟶ V),
      w ≫ f = g → ((obj g hg).1 ⟶ (obj f hf).1))
    (cart : ∀ ⦃V W : S⦄ ⦃f : V ⟶ U⦄ ⦃g : W ⟶ U⦄ (hf : R f) (hg : R g) (w : W ⟶ V)
      (h : w ≫ f = g), p.IsCartesian w (t hf hg w h))
    (comp : ∀ ⦃V W Z : S⦄ ⦃f : V ⟶ U⦄ ⦃g : W ⟶ U⦄ ⦃k : Z ⟶ U⦄ (hf : R f) (hg : R g) (hk : R k)
      (w : W ⟶ V) (w' : Z ⟶ W) (w'' : Z ⟶ V) (h : w ≫ f = g) (h' : w' ≫ g = k)
      (h'' : w'' ≫ f = k), w' ≫ w = w'' → t hf hk w'' h'' = t hg hk w' h' ≫ t hf hg w h) :
    ∃ (x : p.Fiber U) (ζ : ∀ ⦃V : S⦄ (f : V ⟶ U) (hf : R f), (obj f hf).1 ⟶ x.1),
      (∀ ⦃V : S⦄ (f : V ⟶ U) (hf : R f), p.IsCartesian f (ζ f hf)) ∧
        ∀ ⦃V W : S⦄ ⦃f : V ⟶ U⦄ ⦃g : W ⟶ U⦄ (hf : R f) (hg : R g) (w : W ⟶ V)
          (h : w ≫ f = g), t hf hg w h ≫ ζ f hf = ζ g hg := by
  have mem : ∀ ⦃V Z : S⦄ ⦃f : V ⟶ U⦄ (_ : R f) (ε : Z ⟶ V) ⦃e : Z ⟶ U⦄, ε ≫ f = e → R e :=
    fun _ _ _ hf ε _ h => h ▸ R.downward_closed hf ε
  -- the comparison of the chosen pullback with the given object over the composite
  let κ : ∀ ⦃V Z : S⦄ ⦃f : V ⟶ U⦄ (hf : R f) (ε : Z ⟶ V) ⦃e : Z ⟶ U⦄ (h : ε ≫ f = e),
      pullbackFiber p (obj f hf) ε ≅ obj e (mem hf ε h) := fun _ _ f hf ε _ h =>
    fiberIsoOfCartesian ε (Functor.IsPreFibered.pullbackMap (obj f hf).2 ε)
      (t hf (mem hf ε h) ε h) (Functor.IsPreFibered.pullbackMap.IsCartesian _ _)
      (cart hf (mem hf ε h) ε h)
  have κ_fac : ∀ ⦃V Z : S⦄ ⦃f : V ⟶ U⦄ (hf : R f) (ε : Z ⟶ V) ⦃e : Z ⟶ U⦄ (h : ε ≫ f = e),
      Functor.Fiber.fiberInclusion.map (κ hf ε h).hom ≫ t hf (mem hf ε h) ε h =
        Functor.IsPreFibered.pullbackMap (obj f hf).2 ε := fun _ _ _ _ _ _ _ =>
    fiberIsoOfCartesian_hom_fac _ _ _ _ _
  have κ_inv : ∀ ⦃V Z : S⦄ ⦃f : V ⟶ U⦄ (hf : R f) (ε : Z ⟶ V) ⦃e : Z ⟶ U⦄ (h : ε ≫ f = e),
      Functor.Fiber.fiberInclusion.map (κ hf ε h).inv ≫
          Functor.IsPreFibered.pullbackMap (obj f hf).2 ε =
        t hf (mem hf ε h) ε h := fun _ _ _ _ _ _ _ =>
    fiberIsoOfCartesian_inv_fac _ _ _ _ _
  have κ_comp : ∀ ⦃V Z Z' : S⦄ ⦃f : V ⟶ U⦄ (hf : R f) (ε : Z ⟶ V) (γ : Z' ⟶ Z)
      ⦃e : Z ⟶ U⦄ ⦃e' : Z' ⟶ U⦄ (h : ε ≫ f = e) (h' : γ ≫ e = e') (h'' : (γ ≫ ε) ≫ f = e'),
      (pullbackFiberCompIso (obj f hf) ε γ).symm ≪≫ pullbackFiberIso (κ hf ε h) γ ≪≫
        κ (mem hf ε h) γ h' = κ hf (γ ≫ ε) h'' := by
    intro V Z Z' f hf ε γ e e' h h' h''
    apply Iso.ext
    refine fiber_hom_ext_of_cartesian (γ ≫ ε) (t hf (mem hf _ h'') (γ ≫ ε) h'')
      (cart _ _ _ _) _ _ ?_
    rw [κ_fac hf (γ ≫ ε) h'', comp hf (mem hf ε h) (mem hf _ h'') ε γ (γ ≫ ε) h h' h'' rfl]
    simp only [Iso.trans_hom, Iso.symm_hom, pullbackFiberIso_hom, Functor.map_comp]
    -- reassociation across fibre and total category, over abstract morphisms
    have chain : ∀ {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : P} {A : x₀ ⟶ x₁} {B : x₁ ⟶ x₂} {C : x₂ ⟶ x₃}
        {D : x₃ ⟶ x₄} {E : x₄ ⟶ x₅} {G : x₂ ⟶ x₄} {H : x₁ ⟶ x₆} {I : x₆ ⟶ x₄} {J : x₆ ⟶ x₅}
        {F : x₀ ⟶ x₅}, C ≫ D = G → B ≫ G = H ≫ I → I ≫ E = J → A ≫ H ≫ J = F →
        (A ≫ B ≫ C) ≫ D ≫ E = F := by
      intro x₀ x₁ x₂ x₃ x₄ x₅ x₆ A B C D E G H I J F h₁ h₂ h₃ h₄
      subst h₁ h₃ h₄
      simp only [Category.assoc]
      rw [reassoc_of% h₂]
    exact chain (κ_fac (mem hf ε h) γ h') (pullbackFiberHom_fac (κ hf ε h).hom γ)
      (κ_fac hf ε h) (pullbackFiberCompIso'_inv_fac (obj f hf) ε γ _ rfl)
  have iso_eq : ∀ ⦃V W Z : S⦄ ⦃f : V ⟶ U⦄ (hf : R f) ⦃g : W ⟶ U⦄ (hg : R g) (ε : Z ⟶ V)
      (ε' : Z ⟶ W) (heq : ε ≫ f = ε' ≫ g) ⦃e : Z ⟶ U⦄ (h₁ : ε ≫ f = e) (h₂ : ε' ≫ g = e),
      κ hf ε rfl ≪≫ (κ hg ε' heq.symm).symm = κ hf ε h₁ ≪≫ (κ hg ε' h₂).symm := by
    intro V W Z f hf g hg ε ε' heq e h₁ h₂
    subst h₁
    rfl
  let D : SieveDescentDatum p R :=
    { obj := obj
      iso := fun _ _ _ _ hf _ hg ε ε' heq => κ hf ε rfl ≪≫ (κ hg ε' heq.symm).symm
      cocycle := by
        intro V W X Z f hf g hg h hh ε₁ ε₂ ε₃ h₁₂ h₂₃ h₁₃
        rw [iso_eq hg hh ε₂ ε₃ h₂₃ h₁₂.symm h₁₃.symm, iso_eq hf hh ε₁ ε₃ h₁₃ rfl h₁₃.symm,
          iso_eq hf hg ε₁ ε₂ h₁₂ rfl h₁₂.symm]
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
      iso_pullback := by
        intro V W Z Z' f hf g hg ε ε' heq γ
        have h₁ : (γ ≫ ε) ≫ f = γ ≫ ε ≫ f := Category.assoc _ _ _
        have h₂ : (γ ≫ ε') ≫ g = γ ≫ ε ≫ f := by rw [Category.assoc, heq]
        rw [iso_eq hf hg (γ ≫ ε) (γ ≫ ε') (h₁.trans h₂.symm) h₁ h₂,
          ← κ_comp hf ε γ rfl rfl h₁, ← κ_comp hg ε' γ heq.symm rfl h₂]
        have hmap : (pullbackFiberIso (κ hf ε rfl ≪≫ (κ hg ε' heq.symm).symm) γ).hom =
            (pullbackFiberIso (κ hf ε rfl) γ).hom ≫
              (pullbackFiberIso (κ hg ε' heq.symm) γ).inv := by
          simp only [pullbackFiberIso_hom, pullbackFiberIso_inv, Iso.trans_hom, Iso.symm_hom,
            pullbackFiberHom_comp]
        simp only [hmap, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc,
          Iso.hom_inv_id_assoc] }
  obtain ⟨x, ζ, hcart, hglue⟩ := heff D
  refine ⟨x, ζ, hcart, ?_⟩
  intro V W f g hf hg w h
  have hid : t hg hg (𝟙 W) (Category.id_comp g) = 𝟙 _ := by
    have := cart hg hg (𝟙 W) (Category.id_comp g)
    have : p.IsHomLift (𝟙 W) (𝟙 (obj g hg).1) := IsHomLift.id (obj g hg).2
    refine Functor.IsCartesian.ext p (𝟙 W) (t hg hg (𝟙 W) (Category.id_comp g)) _ _ ?_
    rw [Category.id_comp]
    exact (comp hg hg hg (𝟙 W) (𝟙 W) (𝟙 W) _ _ _ (Category.id_comp _)).symm
  have heq : w ≫ f = 𝟙 W ≫ g := by rw [h, Category.id_comp]
  have key := hglue hf hg w (𝟙 W) heq
  have hiso : D.iso hf hg w (𝟙 W) heq = κ hf w h ≪≫ (κ hg (𝟙 W) (Category.id_comp g)).symm :=
    iso_eq hf hg w (𝟙 W) heq h (Category.id_comp g)
  rw [hiso] at key
  have e₁ : Functor.Fiber.fiberInclusion.map (κ hg (𝟙 W) (Category.id_comp g)).inv ≫
      Functor.IsPreFibered.pullbackMap (obj g hg).2 (𝟙 W) ≫ ζ g hg = ζ g hg :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ζ g hg)
      ((κ_inv hg (𝟙 W) (Category.id_comp g)).trans hid)).trans (Category.id_comp _))
  have key' : Functor.Fiber.fiberInclusion.map (κ hf w h).hom ≫ ζ g hg =
      Functor.Fiber.fiberInclusion.map (κ hf w h).hom ≫ t hf hg w h ≫ ζ f hf :=
    (congrArg (Functor.Fiber.fiberInclusion.map (κ hf w h).hom ≫ ·) e₁).symm.trans
      ((Category.assoc _ _ _).symm.trans (key.trans
        ((congrArg (· ≫ ζ f hf) (κ_fac hf w h)).symm.trans (Category.assoc _ _ _))))
  have : IsIso (Functor.Fiber.fiberInclusion.map (κ hf w h).hom) := inferInstance
  exact ((cancel_epi _).1 key').symm

end HodgeAtoms.HilbertGraph
