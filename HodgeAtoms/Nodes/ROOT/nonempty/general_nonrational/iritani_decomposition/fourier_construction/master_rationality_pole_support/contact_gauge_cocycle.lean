module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf.variable_maps
public import StacksFrontier.AlgebraicGeometry.Groupoids.GroupSchemeProperties.EquivariantModule
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.TautologicalDatumBaseChangeSpec

public section

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj
open Stacks.Groupoids

namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false



private theorem contact_cocycle_rotate {C : Type*} [Category* C]
    {A B D E F H I J K L M : C}
    (i : K ≅ M) (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) (d : E ⟶ F)
    (e : F ⟶ H) (f : H ⟶ I) (g : I ⟶ J) (h : J ⟶ M)
    (u : A ⟶ L) {N : C} (v : L ⟶ N) (w : N ⟶ K)
    (eq : u ≫ v ≫ w ≫ i.hom = a ≫ b ≫ c ≫ d ≫ e ≫ f ≫ g ≫ h) :
    a ≫ (b ≫ c ≫ d) ≫ e ≫ (f ≫ g ≫ h) ≫ i.inv = u ≫ v ≫ w := by
  simp only [← Category.assoc] at eq ⊢
  exact (i.comp_inv_eq).mpr eq.symm

private theorem contact_descent_of_comp {D R X : Scheme} ⦃b r m : D ⟶ R⦄ ⦃a q : R ⟶ X⦄
    ⦃ht : m ≫ a = b ≫ a⦄ ⦃hm : b ≫ q = r ≫ a⦄ ⦃hs : m ≫ q = r ≫ q⦄
    {M : X.Modules} ⦃φ : (Scheme.Modules.pullback a).obj M ⟶ (Scheme.Modules.pullback q).obj M⦄
    (hc : (Scheme.Modules.pullbackComp m a).inv.app M ≫
      (Scheme.Modules.pullback m).map φ ≫
      (Scheme.Modules.pullbackComp m q).hom.app M ≫
      (Scheme.Modules.pullbackCongr hs).hom.app M =
    (Scheme.Modules.pullbackCongr ht).hom.app M ≫
      (Scheme.Modules.pullbackComp b a).inv.app M ≫
      (Scheme.Modules.pullback b).map φ ≫
      (Scheme.Modules.pullbackComp b q).hom.app M ≫
      (Scheme.Modules.pullbackCongr hm).hom.app M ≫
      (Scheme.Modules.pullbackComp r a).inv.app M ≫
      (Scheme.Modules.pullback r).map φ ≫
      (Scheme.Modules.pullbackComp r q).hom.app M) :
    ∀ (i : m ≫ a = b ≫ a) (j : b ≫ q = r ≫ a) (k : m ≫ q = r ≫ q),
      IsDescentCocycle b r m a q i j k φ := by
  intro i j k
  unfold IsDescentCocycle reindexHom
  rw [Stacks.Modules.pullbackCongr_symm_hom k]
  refine contact_cocycle_rotate ((Scheme.Modules.pullbackCongr k).app M)
    _ _ _ _ _ _ _ _ _ _ _ ?_
  exact hc

/-- The cocycle of a coherent linearization in the descent convention. -/
theorem contact_linearization_cocycle {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} {p : X ⟶ S} [ModObj G (Over.mk p)] {M : X.Modules}
    (lin : CoherentLinearizationGeneral (G := G) p M) :
    let a := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))
    let q := (Over.forget S).map (snd G (Over.mk p))
    let m := (Over.forget S).map (μ[G] ▷ (Over.mk p))
    let b := (Over.forget S).map
      ((α_ G G (Over.mk p)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk p)))
    let r := (Over.forget S).map ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ (Over.mk p)))
    ∀ (ht : m ≫ a = b ≫ a) (hm : b ≫ q = r ≫ a) (hs : m ≫ q = r ≫ q),
      IsDescentCocycle b r m a q ht hm hs lin.pullbackIso.hom := by
  intro a q m b r ht hm hs
  have H := contact_descent_of_comp lin.cocycle
  exact H ht hm hs

/-- Evaluate the cocycle at two changes of mark, after a change of base scheme. -/
theorem contact_gauge_cocycle {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} {p : X ⟶ S} [ModObj G (Over.mk p)] {M : X.Modules}
    (lin : CoherentLinearizationGeneral (G := G) p M)
    {U : Over S} {V : Scheme} (e : V ⟶ U.left) (g h : U ⟶ G) (x : U ⟶ Over.mk p) :
    let a := (ModObj.smul (M := G) (X := Over.mk p)).left
    let q := (snd G (Over.mk p)).left
    let b := e ≫ (lift h (g • x)).left
    let r := e ≫ (lift g x).left
    let m := e ≫ (lift (h * g) x).left
    ∀ (ht : m ≫ a = b ≫ a) (hm : b ≫ q = r ≫ a) (hs : m ≫ q = r ≫ q),
      IsDescentCocycle b r m a q ht hm hs lin.pullbackIso.hom := by
  intro a q b r m ht hm hs
  let Y := Over.mk p
  let d := e ≫ (lift (lift h g) x).left
  let m₀ := (μ[G] ▷ Y).left
  let b₀ := ((α_ G G Y).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk p))).left
  let r₀ := ((α_ G G Y).hom ≫ snd G (G ⊗ Y)).left
  have ht₀ : m₀ ≫ a = b₀ ≫ a := by
    dsimp only [m₀, a, b₀, Y]
    rw [← Over.comp_left, ← Over.comp_left, ModObj.mul_smul_self, Category.assoc]
  have hm₀ : b₀ ≫ q = r₀ ≫ a := by
    dsimp only [b₀, r₀, q, a, Y]
    rw [← Over.comp_left, ← Over.comp_left, Category.assoc, Category.assoc, whiskerLeft_snd]
  have hs₀ : m₀ ≫ q = r₀ ≫ q := by
    dsimp only [m₀, r₀, q, Y]
    rw [← Over.comp_left, ← Over.comp_left, whiskerRight_snd, Category.assoc, associator_hom_snd_snd]
  refine isDescentCocycle_precomp d b₀ r₀ m₀ a q ht₀ hm₀ hs₀ lin.pullbackIso.hom
    (contact_linearization_cocycle lin ht₀ hm₀ hs₀) b r m ?_ ?_ ?_ ht hm hs
  · dsimp only [d, b₀, b, Y]
    rw [Category.assoc, ← Over.comp_left, lift_lift_associator_hom_assoc,
      lift_whiskerLeft, Hom.smul_def]
  · dsimp only [d, r₀, r, Y]
    rw [Category.assoc, ← Over.comp_left, lift_lift_associator_hom_assoc, lift_snd]
  · dsimp only [d, m₀, m, Y]
    rw [Category.assoc, ← Over.comp_left, lift_whiskerRight, Hom.mul_def]

end HodgeAtoms
