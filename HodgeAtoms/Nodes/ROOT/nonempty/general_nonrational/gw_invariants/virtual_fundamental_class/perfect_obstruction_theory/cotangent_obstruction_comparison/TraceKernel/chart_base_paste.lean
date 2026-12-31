module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_chart_transfer
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
public meta import HodgeAtoms.Blueprint.Attr
public noncomputable section
namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "Der" X:max => DerivedCategory (DifferentialStackModules X)


/-- Cancel the two comparison isomorphisms in the pasted chart diagram. -/
theorem traceKernel_base_paste_formal {C : Type*} [Category* C]
    {A₀ A₁ A₂ A₃ A₄ A₅ B₀ B₁ B₂ B₃ B₄ B₅ D : C}
    (l : B₀ ≅ B₁) (t : B₃ ≅ B₂) (u : A₁ ≅ B₁) (w : A₃ ≅ B₃)
    {a : A₀ ⟶ A₁} {b : A₁ ⟶ A₂} {c : A₃ ⟶ A₂} {c' : A₂ ⟶ A₃}
    {d : A₀ ⟶ A₄} {e : A₄ ⟶ A₅} {p : A₅ ⟶ A₃} {p' : A₃ ⟶ A₅}
    {f : A₀ ⟶ B₀} {g : A₂ ⟶ B₂} {h : A₄ ⟶ B₄} {i : A₅ ⟶ B₅}
    {j : B₀ ⟶ D} {k : B₄ ⟶ D} {k' : D ⟶ B₄} {r : B₄ ⟶ B₅}
    (ia : IsIso a) (hl : a ≫ u.hom = f ≫ l.hom) (ht : c ≫ g = w.hom ≫ t.hom)
    (he : e ≫ i = h ≫ r) (hd : d ≫ h ≫ k = f ≫ j)
    (hc : a ≫ b ≫ c' = d ≫ e ≫ p) (ic : c' ≫ c = 𝟙 _) (ip : p ≫ p' = 𝟙 _)
    (ik : k ≫ k' = 𝟙 _) :
    l.inv ≫ j ≫ k' ≫ r = (u.inv ≫ b ≫ g) ≫ t.inv ≫ w.inv ≫ p' ≫ i := by
  have gg : g = c' ≫ w.hom ≫ t.hom := by rw [← ht, ← Category.assoc, ic, Category.id_comp]
  have ff : f = a ≫ u.hom ≫ l.inv := by rw [← Category.assoc, hl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hh : d ≫ h = f ≫ j ≫ k' := by rw [← Category.assoc, ← hd]; simp only [Category.assoc, ik, Category.comp_id]
  have aa : a ≫ b ≫ c' ≫ p' = d ≫ e := by
    rw [← Category.assoc b, ← Category.assoc a, hc]
    simp only [Category.assoc, ip, Category.comp_id]
  have step : u.hom ≫ l.inv ≫ j ≫ k' ≫ r = b ≫ c' ≫ p' ≫ i := by
    apply (cancel_epi a).mp
    have hx := congrArg (fun z => z ≫ r) hh
    have hy := congrArg (fun z => z ≫ i) aa
    rw [ff] at hx
    simp only [Category.assoc, ← he] at hx hy ⊢
    exact hx.symm.trans hy.symm
  rw [gg]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← step, Iso.inv_hom_id_assoc]

/-- Coherence of the two paths to the base cotangent complex on a test chart. -/
theorem traceKernel_chart_base_paste
    {M T U W A : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hT : IsDeligneMumford T) (hU : IsDeligneMumford U)
    (hW : IsDeligneMumford W) (hA : IsDeligneMumford A)
    (π : St U ⟶ St M) (g : St T ⟶ St M)
    (v : St A ⟶ St W) (m : St W ⟶ St U) (r : St W ⟶ St M)
    (L : St A ⟶ St U) (t a : St A ⟶ St T)
    (eL : v ≫ m ≅ L) (et : a ≅ t) (θ : L ≫ π ≅ t ≫ g)
    (e : m ≫ π ≅ r) (p : v ≫ r ≅ a ≫ g)
    (hc : Bicategory.whiskerRightIso eL π ≪≫ θ ≪≫ (Bicategory.whiskerRightIso et g).symm =
      (α_ v m π) ≪≫ Bicategory.whiskerLeftIso v e ≪≫ p)
    (K : Der M) :
    let E := (dmStackDerivedPullback π hM hU).obj K
    let e₀ := (dmDerivedPullbackCompIso π L hM hU hA).inv.app K ≫
        (dmEtaleDerivedTwoMorphism hM hA θ).hom.app K ≫
        (dmDerivedPullbackCompIso g t hM hT hA).hom.app K
    let i := dmEtaleDerivedTwoMorphism hM hA p.symm ≪≫ dmDerivedPullbackCompIso r v hM hW hA
    (dmEtaleDerivedTwoMorphism hU hA eL).inv.app E ≫
      (dmDerivedPullbackCompIso m v hU hW hA).hom.app E ≫
      (dmStackDerivedPullback v hW hA).map
        ((dmDerivedPullbackCompIso π m hM hU hW).inv.app K ≫
          (dmEtaleDerivedTwoMorphism hM hW e).hom.app K) =
    e₀ ≫ (dmEtaleDerivedTwoMorphism hT hA et).inv.app ((dmStackDerivedPullback g hM hT).obj K) ≫
      ((dmDerivedPullbackCompIso g a hM hT hA).symm.app K).hom ≫ i.hom.app K := by
  intro E e₀ i
  have cell := congrArg (fun z => (dmEtaleDerivedTwoMorphism hM hA z).hom.app K) hc
  simp only [dmEtaleDerivedTwoMorphism_trans_app] at cell
  have inv : ∀ {f f' : St A ⟶ St M} (z : f ≅ f'),
      (dmEtaleDerivedTwoMorphism hM hA z.symm).hom.app K ≫
        (dmEtaleDerivedTwoMorphism hM hA z).hom.app K = 𝟙 _ := by
    intro f f' z
    rw [← dmEtaleDerivedTwoMorphism_trans_app, Iso.symm_self_id, dmEtaleDerivedTwoMorphism_refl_app]
  rw [CategoryTheory.Functor.map_comp]
  exact traceKernel_base_paste_formal
    ((dmEtaleDerivedTwoMorphism hU hA eL).app E)
    ((dmEtaleDerivedTwoMorphism hT hA et).app ((dmStackDerivedPullback g hM hT).obj K))
    ((dmDerivedPullbackCompIso π L hM hU hA).app K)
    ((dmDerivedPullbackCompIso g a hM hT hA).app K)
    (a := (dmEtaleDerivedTwoMorphism hM hA (Bicategory.whiskerRightIso eL π)).hom.app K)
    (k' := (dmStackDerivedPullback v hW hA).map ((dmDerivedPullbackCompIso π m hM hU hW).inv.app K))
    (p' := (dmEtaleDerivedTwoMorphism hM hA p.symm).hom.app K)
    (by infer_instance)
    (dmDerivedPullbackCompIso_whiskerRight_app hM hU hA π eL K)
    (dmDerivedPullbackCompIso_whiskerRight_app hM hT hA g et K)
    (dmDerivedPullbackCompIso_whiskerLeft_app hM hW hA v e K)
    (dmDerivedPullbackCompIso_assoc_app hM hU hW hA π m v K)
    cell (inv (Bicategory.whiskerRightIso et g))
    (by rw [← dmEtaleDerivedTwoMorphism_trans_app, Iso.self_symm_id, dmEtaleDerivedTwoMorphism_refl_app])
    (by rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app]; exact (dmStackDerivedPullback v hW hA).map_id _)

end HodgeAtoms.Stack
