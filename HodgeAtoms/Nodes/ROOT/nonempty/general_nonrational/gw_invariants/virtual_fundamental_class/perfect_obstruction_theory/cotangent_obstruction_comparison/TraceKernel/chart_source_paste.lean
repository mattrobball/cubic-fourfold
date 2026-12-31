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


/-- Paste naturality of an augmentation with two associativity squares and a comparison cell. -/
theorem traceKernel_source_paste_formal {C : Type*} [Category* C]
    {L₀ L₁ L₂ D₀ D₁ D₂ D₃ D₄ D₅ D₆ D₇ D₈ D₉ B₀ B₁ B₂ B₃ B₄ K₁ K₂ K₃ : C}
    {t : L₀ ⟶ L₁} {c : L₁ ⟶ L₂} {a : L₀ ⟶ D₀} {a' : L₁ ⟶ D₁} {a'' : L₂ ⟶ D₂}
    {e : D₀ ⟶ D₃} {u : D₃ ⟶ D₄} {u' : D₄ ⟶ D₃} {w : D₄ ⟶ D₅}
    {v : D₅ ⟶ D₁} {f : D₁ ⟶ D₂} {g : D₂ ⟶ D₆} {h : D₅ ⟶ D₇}
    {i : D₇ ⟶ D₆} {j : D₄ ⟶ D₈} {k : D₈ ⟶ D₇} {l : D₃ ⟶ D₉} {m : D₉ ⟶ B₀} {o : B₀ ⟶ B₁}
    {n : D₈ ⟶ B₀} {b : D₈ ⟶ B₂} {b' : D₇ ⟶ B₃} {b'' : D₆ ⟶ B₄}
    {r : B₁ ⟶ B₂} {q : B₂ ⟶ B₃} {p : B₃ ⟶ B₄}
    {s : B₂ ⟶ K₁} {s' : B₃ ⟶ K₂} {s'' : B₄ ⟶ K₃} {x : K₁ ⟶ K₂} {y : K₂ ⟶ K₃}
    (ht : a ≫ e ≫ u ≫ w ≫ v = t ≫ a') (hc : a' ≫ f = c ≫ a'')
    (hv : v ≫ f ≫ g = h ≫ i) (hw : w ≫ h = j ≫ k)
    (hu : u' ≫ l ≫ m = j ≫ n) (hi : u ≫ u' = 𝟙 _)
    (hb : b' ≫ p = i ≫ b'') (hs : s' ≫ y = p ≫ s'')
    (hk : b ≫ q = k ≫ b') (hx : s ≫ x = q ≫ s') (hn : b = n ≫ o ≫ r) :
    t ≫ c ≫ a'' ≫ g ≫ b'' ≫ s'' = (a ≫ (e ≫ l) ≫ (m ≫ o) ≫ r ≫ s) ≫ x ≫ y := by
  rw [← Category.assoc c, ← hc, Category.assoc, ← Category.assoc t, ← ht]
  simp only [Category.assoc]
  rw [← Category.assoc f g, ← Category.assoc v, hv]
  simp only [Category.assoc]
  rw [← Category.assoc w h, hw, Category.assoc, ← Category.assoc i, ← hb, Category.assoc b',
    ← hs, ← Category.assoc k, ← hk, Category.assoc b, ← Category.assoc q, ← hx]
  rw [hn]
  simp only [Category.assoc]
  rw [← Category.assoc j, ← hu, Category.assoc, ← Category.assoc u, hi, Category.id_comp, Category.assoc l]

/-- Transport of an augmented differential across two factorizations of a point. -/
theorem traceKernel_chart_source_paste
    {Y U P W A : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y) (hU : IsDeligneMumford U) (hP : IsDeligneMumford P)
    (hW : IsDeligneMumford W) (hA : IsDeligneMumford A)
    (F : St U ⟶ St Y) (l : St P ⟶ St U) (R : St A ⟶ St P)
    (m : St W ⟶ St U) (v : St A ⟶ St W) (f : St A ⟶ St Y)
    (ef : f ≅ R ≫ l ≫ F) (eL : v ≫ m ≅ R ≫ l)
    {L D : Der Y} (a : L ⟶ D) {B K : Der U}
    (b : (dmStackDerivedPullback F hY hU).obj D ⟶ B) (s : B ⟶ K) :
    let τ := ef ≪≫ (α_ R l F).symm ≪≫ Bicategory.whiskerRightIso eL.symm F ≪≫ (α_ v m F)
    let i := (dmEtaleDerivedTwoMorphism hY hA ef).app D ≪≫
      (dmDerivedPullbackCompIso (l ≫ F) R hY hP hA).app D
    let d := (dmDerivedPullbackCompIso F l hY hU hP).hom.app D ≫
      (dmStackDerivedPullback l hU hP).map b
    let J := dmStackDerivedPullback m hU hW
    (dmEtaleDerivedTwoMorphism hY hA τ).hom.app L ≫
      (dmDerivedPullbackCompIso (m ≫ F) v hY hW hA).hom.app L ≫
      (dmStackDerivedPullback v hW hA).map
        ((dmStackDerivedPullback (m ≫ F) hY hW).map a ≫
          (dmDerivedPullbackCompIso F m hY hU hW).hom.app D ≫ J.map b ≫ J.map s) =
    ((dmStackDerivedPullback f hY hA).map a ≫ i.hom ≫
      (dmStackDerivedPullback R hP hA).map d ≫
      (dmDerivedPullbackCompIso l R hU hP hA).inv.app B ≫
      (dmStackDerivedPullback (R ≫ l) hU hA).map s) ≫
    (dmEtaleDerivedTwoMorphism hU hA eL).inv.app K ≫
      (dmDerivedPullbackCompIso m v hU hW hA).hom.app K := by
  intro τ i d J
  have ht := (dmEtaleDerivedTwoMorphism hY hA τ).hom.naturality a
  dsimp only [τ] at ht ⊢
  simp only [dmEtaleDerivedTwoMorphism_trans_app] at ht ⊢
  have hw := dmDerivedPullbackCompIso_whiskerRight_app hY hU hA F eL.symm D
  have inv : ∀ Z, (dmEtaleDerivedTwoMorphism hU hA eL.symm).hom.app Z =
      (dmEtaleDerivedTwoMorphism hU hA eL).inv.app Z := by
    intro Z
    apply (cancel_mono ((dmEtaleDerivedTwoMorphism hU hA eL).hom.app Z)).mp
    rw [← dmEtaleDerivedTwoMorphism_trans_app, Iso.symm_self_id, dmEtaleDerivedTwoMorphism_refl_app,
      Iso.inv_hom_id_app]
  rw [inv] at hw
  have hn := (dmDerivedPullbackCompIso l R hU hP hA).inv.naturality b
  simp only [CategoryTheory.Functor.comp_map] at hn
  have hb := (dmDerivedPullbackCompIso m v hU hW hA).hom.naturality b
  have hs := (dmDerivedPullbackCompIso m v hU hW hA).hom.naturality s
  have hk := (dmEtaleDerivedTwoMorphism hU hA eL).inv.naturality b
  have hx := (dmEtaleDerivedTwoMorphism hU hA eL).inv.naturality s
  have hc := (dmDerivedPullbackCompIso (m ≫ F) v hY hW hA).hom.naturality a
  have hu := dmDerivedPullbackCompIso_assoc_app hY hU hP hA F l R D
  have hv := dmDerivedPullbackCompIso_assoc_app hY hU hW hA F m v D
  dsimp only [d, J]
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  exact traceKernel_source_paste_formal
    (o := (dmStackDerivedPullback R hP hA).map ((dmStackDerivedPullback l hU hP).map b))
    (r := (dmDerivedPullbackCompIso l R hU hP hA).inv.app B)
    (u' := (dmEtaleDerivedTwoMorphism hY hA (α_ R l F)).hom.app D) ht hc hv hw hu
    (by rw [← dmEtaleDerivedTwoMorphism_trans_app, Iso.symm_self_id, dmEtaleDerivedTwoMorphism_refl_app])
    hb hs hk hx (by
      rw [hn, ← Category.assoc, Iso.hom_inv_id_app]; exact (Category.id_comp _).symm)

end HodgeAtoms.Stack
