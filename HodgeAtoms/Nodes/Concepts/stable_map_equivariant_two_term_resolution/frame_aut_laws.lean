module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
import Mathlib.CategoryTheory.Yoneda

public noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

universe u v

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    (D : C → Type u) [∀ T, Category.{v} (D T)] (X : ∀ T, D T)
    {G U W : C} [GrpObj G] [ModObj G W] (π : W ⟶ U)
    (a : ∀ T, (T ⟶ G) ≃ (X T ≅ X T))
    (Y : ∀ T, (T ⟶ U) → D T)
    (b : ∀ T (p : T ⟶ U), {x : T ⟶ W // x ≫ π = p} ≃ (X T ≅ Y T p))
    (hb : ∀ T (p : T ⟶ U) (x : {x : T ⟶ W // x ≫ π = p}) (g : T ⟶ G),
      g • x.val = ((b T p).symm (a T g ≪≫ b T p x)).val)

include hb
/-- A map of represented comparison fibres given by postcomposition at each point is equivariant for the automorphism action by precomposition. -/
theorem frameIsoChartChange {U' W' : C} [ModObj G W'] (π' : W' ⟶ U')
    (Y' : ∀ T, (T ⟶ U') → D T)
    (b' : ∀ T (p : T ⟶ U'), {x : T ⟶ W' // x ≫ π' = p} ≃ (X T ≅ Y' T p))
    (hb' : ∀ T (p : T ⟶ U') (x : {x : T ⟶ W' // x ≫ π' = p}) (g : T ⟶ G),
      g • x.val = ((b' T p).symm (a T g ≪≫ b' T p x)).val)
    (f : W ⟶ W') (k : U ⟶ U') (hf : f ≫ π' = π ≫ k)
    (hc : ∀ T (p : T ⟶ U), ∃ β : Y T p ≅ Y' T (p ≫ k),
      ∀ x : {x : T ⟶ W // x ≫ π = p},
        b' T (p ≫ k) ⟨x.val ≫ f, by rw [Category.assoc,hf,← Category.assoc,x.property]⟩ =
          b T p x ≪≫ β) : IsModHom G f := by
  have pt (T : C) (g : T ⟶ G) (w : T ⟶ W) : (g • w) ≫ f = g • (w ≫ f) := by
    let p := w ≫ π
    let x : {x : T ⟶ W // x ≫ π = p} := ⟨w,rfl⟩
    let x' : {x : T ⟶ W' // x ≫ π' = p ≫ k} :=
      ⟨w ≫ f, by rw [Category.assoc,hf,← Category.assoc]⟩
    let y := (b T p).symm (a T g ≪≫ b T p x)
    obtain ⟨β,hβ⟩ := hc T p
    have h : b' T (p ≫ k) x' = b T p x ≪≫ β := hβ x
    refine ((congrArg (· ≫ f) (hb T p x g)).trans ?_).trans (hb' T (p ≫ k) x' g).symm
    let z : {x : T ⟶ W' // x ≫ π' = p ≫ k} :=
      ⟨y.val ≫ f, by rw [Category.assoc,hf,← Category.assoc,y.property]⟩
    refine congrArg Subtype.val (show z = (b' T (p ≫ k)).symm _ from ?_)
    apply (b' T (p ≫ k)).injective
    rw [show b' T (p ≫ k) z = _ from hβ y, Equiv.apply_symm_apply, h]
    simp only [Equiv.apply_symm_apply,Iso.trans_assoc]
  refine ⟨?_⟩
  have eq := pt (G ⊗ W) (fst G W) (snd G W)
  rw [Hom.smul_def, lift_fst_snd, Category.id_comp, Hom.smul_def] at eq
  change γ[G,W] ≫ f = G ◁ f ≫ γ[G,W']
  rw [eq]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp

set_option backward.isDefEq.respectTransparency false in
/-- A section of a represented isomorphism family trivializes it equivariantly for the precomposition action of the represented automorphism group. -/
theorem frameIsoChartTrivialization (s : U ⟶ W) (hs : s ≫ π = 𝟙 U) :
    ∃ w : G ⊗ U ≅ W, w.hom ≫ π = snd G U ∧
      @IsModHom _ _ _ _ _ _ G _ _ W (TauCeti.freeModObj G U) _ w.hom := by
  let φ := G ◁ s ≫ γ[G,W]
  have hφ (T : C) (g : T ⟶ G) (p : T ⟶ U) :
      lift g p ≫ φ = g • (p ≫ s) := by
    have h : lift g p ≫ G ◁ s = lift g (p ≫ s) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ γ[G,W]) h)
  let t (T : C) (p : T ⟶ U) : {x : T ⟶ W // x ≫ π = p} :=
    ⟨p ≫ s, by rw [Category.assoc,hs,Category.comp_id]⟩
  have hp (T : C) (g : T ⟶ G) (p : T ⟶ U) :
      lift g p ≫ φ = ((b T p).symm (a T g ≪≫ b T p (t T p))).val :=
    (hφ T g p).trans (hb T p (t T p) g)
  have hπ : φ ≫ π = snd G U := by
    have h := hp (G ⊗ U) (fst G U) (snd G U)
    rw [lift_fst_snd,Category.id_comp] at h
    exact (congrArg (· ≫ π) h).trans ((b _ (snd G U)).symm
      (a _ (fst G U) ≪≫ b _ (snd G U) (t _ (snd G U)))).property
  have his : IsIso φ := by
    apply isIso_of_yoneda_map_bijective
    intro T
    constructor
    · intro x y h
      change x ≫ φ = y ≫ φ at h
      have he : x ≫ snd G U = y ≫ snd G U := by rw [← hπ,← Category.assoc,h,Category.assoc]
      have hx := hp T (x ≫ fst G U) (x ≫ snd G U)
      have hy := hp T (y ≫ fst G U) (y ≫ snd G U)
      simp only [← comp_lift,lift_fst_snd,Category.comp_id] at hx hy
      rw [he] at hx
      have heq := (b T (y ≫ snd G U)).symm.injective
        (Subtype.ext (hx.symm.trans (h.trans hy)))
      apply CartesianMonoidalCategory.hom_ext
      · apply (a T).injective
        exact (Iso.ext ((cancel_mono (b T _ (t T (y ≫ snd G U))).hom).1
          (congrArg Iso.hom heq)))
      · exact he
    · intro x
      let p := x ≫ π
      let y : {x : T ⟶ W // x ≫ π = p} := ⟨x,rfl⟩
      let g := (a T).symm (b T p y ≪≫ (b T p (t T p)).symm)
      refine ⟨lift g p, (hp T g p).trans ?_⟩
      simp [g,y]
  refine ⟨asIso φ,hπ,?_⟩
  have hγ : (G ◁ s ≫ γ[G,W]) = φ := rfl
  let : ModObj G (G ⊗ U) := TauCeti.freeModObj G U
  refine ⟨?_⟩
  change γ[G,G ⊗ U] ≫ φ = G ◁ φ ≫ γ[G,W]
  have hfree : γ[G,G ⊗ U] = (α_ G G U).inv ≫ (μ[G] ▷ U) := TauCeti.freeMod_smul G U
  have hA : G ◁ γ[G,W] ≫ γ[G,W] = (α_ G G W).inv ≫ μ[G] ▷ W ≫ γ[G,W] :=
    ModObj.assoc_flip (M := G) W
  rw [hfree, ← hγ, whiskerLeft_comp, Category.assoc, Category.assoc, hA,
    associator_inv_naturality_right_assoc, ← whisker_exchange_assoc]

end HodgeAtoms
