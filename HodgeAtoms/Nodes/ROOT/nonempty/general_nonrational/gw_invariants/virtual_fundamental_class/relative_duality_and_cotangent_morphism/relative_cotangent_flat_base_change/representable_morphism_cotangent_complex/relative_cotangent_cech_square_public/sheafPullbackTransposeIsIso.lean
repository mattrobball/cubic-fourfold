module

public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Limits.Types.Filtered
import StacksFrontier.CategoryTheory.Sites.SheafPullbackEssentialImage

public section

namespace HodgeAtoms

open CategoryTheory Limits Opposite

universe w v₁ v₂ u₁ u₂

/-- Let `u : C ⥤ D` be a continuous, representably flat functor of sites, with inverse image
of sheaves of sets computed as the sheafified left Kan extension. A morphism
`ν : F ⟶ u_* T` has invertible adjoint transpose `u⁻¹ F ⟶ T` when
* every section of `T` is, locally, the restriction along some `V' ⟶ u W` of `ν` applied to a
  section of `F` over `W`, and
* two sections of `F` over `W` whose images under `ν` agree after restriction along
  `k : V ⟶ u W` agree, locally on `V`, after restriction along some `W' ⟶ W` through which `k`
  factors. -/
theorem sheafPullback_transpose_isIso_of_local
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (u : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) [u.IsContinuous J K]
    [HasWeakSheafify K (Type w)] [K.WEqualsLocallyBijective (Type w)]
    [∀ P : Cᵒᵖ ⥤ Type w, u.op.HasPointwiseLeftKanExtension P] [RepresentablyFlat u]
    (F : Sheaf J (Type w)) (T : Sheaf K (Type w))
    (ν : F ⟶ (u.sheafPushforwardContinuous (Type w) J K).obj T)
    (hgen : ∀ ⦃V : D⦄ (t : T.obj.obj (op V)), ∃ S ∈ K V, ∀ ⦃V' : D⦄ ⦃g : V' ⟶ V⦄, S g →
      ∃ (W : C) (k : V' ⟶ u.obj W) (y : F.obj.obj (op W)),
        T.obj.map k.op (ν.hom.app (op W) y) = T.obj.map g.op t)
    (heq : ∀ ⦃W : C⦄ (y₁ y₂ : F.obj.obj (op W)) ⦃V : D⦄ (k : V ⟶ u.obj W),
      T.obj.map k.op (ν.hom.app (op W) y₁) = T.obj.map k.op (ν.hom.app (op W) y₂) →
      ∃ S ∈ K V, ∀ ⦃V' : D⦄ ⦃g : V' ⟶ V⦄, S g →
        ∃ (W' : C) (p : W' ⟶ W) (k' : V' ⟶ u.obj W'),
          k' ≫ u.map p = g ≫ k ∧ F.obj.map p.op y₁ = F.obj.map p.op y₂) :
    IsIso (((Functor.sheafPullbackConstruction.sheafAdjunctionContinuous u (Type w) J K).homEquiv
      F T).symm ν) := by
  have hfilt : ∀ V : D, IsFiltered (CostructuredArrow u.op (op V)) := fun V =>
    IsFiltered.of_equivalence (structuredArrowOpEquivalence u V)
  let Fl := u.op.lan.obj F.obj
  let α : F.obj ⟶ u.op ⋙ Fl := u.op.lanUnit.app F.obj
  let P := (Functor.sheafPullbackConstruction.sheafPullback u (Type w) J K).obj F
  let σ : Fl ⟶ P.obj := toSheafify K Fl
  -- the transpose on unit images
  have hunit : ∀ τ' : P ⟶ T,
      (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous u (Type w) J K).homEquiv
        F T τ' = ν → ∀ (W : C) (y : F.obj.obj (op W)),
      τ'.hom.app (op (u.obj W)) (σ.app (op (u.obj W)) (α.app (op W) y)) = ν.hom.app (op W) y := by
    intro τ' h1 W y
    rw [Adjunction.homEquiv_unit] at h1
    subst h1
    exact (congrArg (τ'.hom.app (op (u.obj W)))
      (Stacks.CategoryTheory.Presheaf.sheafAdjunctionContinuous_unit_app_hom_app_apply J F W y)).symm
  obtain ⟨τ, hτdef⟩ : ∃ τ, τ = ((Functor.sheafPullbackConstruction.sheafAdjunctionContinuous u
      (Type w) J K).homEquiv F T).symm ν := ⟨_, rfl⟩
  rw [← hτdef]
  have hunit := hunit τ (by rw [hτdef]; exact Equiv.apply_symm_apply _ ν)
  -- naturality of the unit of the left Kan extension
  have hα : ∀ {W W' : C} (p : W' ⟶ W) (y : F.obj.obj (op W)),
      Fl.map (u.map p).op (α.app (op W) y) = α.app (op W') (F.obj.map p.op y) :=
    fun p y => (NatTrans.naturality_apply α p.op y).symm
  -- naturality of the sheafification map
  have hσ : ∀ {V V' : D} (f : V' ⟶ V) (x : Fl.obj (op V)),
      σ.app (op V') (Fl.map f.op x) = P.obj.map f.op (σ.app (op V) x) :=
    fun f x => NatTrans.naturality_apply σ f.op x
  -- naturality of the transpose
  have hτ : ∀ {V V' : D} (f : V' ⟶ V) (x : P.obj.obj (op V)),
      τ.hom.app (op V') (P.obj.map f.op x) = T.obj.map f.op (τ.hom.app (op V) x) :=
    fun f x => NatTrans.naturality_apply τ.hom f.op x
  -- the transpose on a general generator
  have hgenτ : ∀ {V : D} (W : C) (k : V ⟶ u.obj W) (y : F.obj.obj (op W)),
      τ.hom.app (op V) (σ.app (op V) (Fl.map k.op (α.app (op W) y))) =
        T.obj.map k.op (ν.hom.app (op W) y) := by
    intro V W k y
    calc τ.hom.app (op V) (σ.app (op V) (Fl.map k.op (α.app (op W) y)))
        = τ.hom.app (op V) (P.obj.map k.op (σ.app (op (u.obj W)) (α.app (op W) y))) :=
          congrArg _ (hσ k _)
      _ = T.obj.map k.op (τ.hom.app (op (u.obj W)) (σ.app (op (u.obj W)) (α.app (op W) y))) :=
          hτ k _
      _ = T.obj.map k.op (ν.hom.app (op W) y) := congrArg _ (hunit W y)
  refine (Sheaf.isLocallyBijective_iff_isIso τ).1 ⟨⟨fun {V} x y hxy => ?_⟩, ⟨fun {V} t => ?_⟩⟩
  · -- local injectivity
    refine K.transitive (Presheaf.imageSieve_mem K (toSheafify K Fl) x) _ fun V₁ h₁ hh₁ => ?_
    obtain ⟨z₁, hz₁⟩ := hh₁
    have hz₁' : σ.app (op V₁) z₁ = P.obj.map h₁.op x := hz₁
    refine K.transitive (Presheaf.imageSieve_mem K (toSheafify K Fl) (P.obj.map h₁.op y)) _
      fun V₂ h₂ hh₂ => ?_
    obtain ⟨z₂, hz₂⟩ := hh₂
    have hz₂' : σ.app (op V₂) z₂ = P.obj.map h₂.op (P.obj.map h₁.op y) := hz₂
    obtain ⟨W₁, k₁, y₁, hy₁⟩ := Stacks.CategoryTheory.Presheaf.exists_lan_map_lanUnit (u := u) F.obj (Fl.map h₂.op z₁)
    obtain ⟨W₂, k₂, y₂, hy₂⟩ := Stacks.CategoryTheory.Presheaf.exists_lan_map_lanUnit (u := u) F.obj z₂
    let g₁ : CostructuredArrow u.op (op V₂) := CostructuredArrow.mk k₁.op
    let g₂ : CostructuredArrow u.op (op V₂) := CostructuredArrow.mk k₂.op
    let g := IsFiltered.max g₁ g₂
    let φ₁ := IsFiltered.leftToMax g₁ g₂
    let φ₂ := IsFiltered.rightToMax g₁ g₂
    have hφ₁ : g.hom.unop ≫ u.map φ₁.left.unop = k₁ :=
      congrArg Quiver.Hom.unop (CostructuredArrow.w φ₁)
    have hφ₂ : g.hom.unop ≫ u.map φ₂.left.unop = k₂ :=
      congrArg Quiver.Hom.unop (CostructuredArrow.w φ₂)
    let k := g.hom.unop
    let W := g.left.unop
    let y₁' := F.obj.map φ₁.left y₁
    let y₂' := F.obj.map φ₂.left y₂
    have e₁ : Fl.map h₂.op z₁ = Fl.map k.op (α.app (op W) y₁') := by
      rw [← hy₁, ← hφ₁, op_comp, Fl.map_comp, types_comp_apply]
      exact congrArg (Fl.map k.op) (hα φ₁.left.unop y₁)
    have e₂ : z₂ = Fl.map k.op (α.app (op W) y₂') := by
      rw [← hy₂, ← hφ₂, op_comp, Fl.map_comp, types_comp_apply]
      exact congrArg (Fl.map k.op) (hα φ₂.left.unop y₂)
    have ex : P.obj.map (h₂ ≫ h₁).op x = σ.app (op V₂) (Fl.map k.op (α.app (op W) y₁')) := by
      calc P.obj.map (h₂ ≫ h₁).op x = P.obj.map h₂.op (P.obj.map h₁.op x) := by
            rw [op_comp, Functor.map_comp_apply]
        _ = P.obj.map h₂.op (σ.app (op V₁) z₁) := by rw [hz₁']
        _ = σ.app (op V₂) (Fl.map h₂.op z₁) := (hσ h₂ z₁).symm
        _ = _ := congrArg _ e₁
    have ey : P.obj.map (h₂ ≫ h₁).op y = σ.app (op V₂) (Fl.map k.op (α.app (op W) y₂')) := by
      calc P.obj.map (h₂ ≫ h₁).op y = P.obj.map h₂.op (P.obj.map h₁.op y) := by
            rw [op_comp, Functor.map_comp_apply]
        _ = σ.app (op V₂) z₂ := hz₂'.symm
        _ = _ := congrArg _ e₂
    have hT : T.obj.map k.op (ν.hom.app (op W) y₁') =
        T.obj.map k.op (ν.hom.app (op W) y₂') := by
      calc T.obj.map k.op (ν.hom.app (op W) y₁')
          = τ.hom.app (op V₂) (σ.app (op V₂) (Fl.map k.op (α.app (op W) y₁'))) :=
            (hgenτ W k y₁').symm
        _ = τ.hom.app (op V₂) (P.obj.map (h₂ ≫ h₁).op x) := congrArg _ ex.symm
        _ = T.obj.map (h₂ ≫ h₁).op (τ.hom.app V x) := hτ _ _
        _ = T.obj.map (h₂ ≫ h₁).op (τ.hom.app V y) := congrArg _ hxy
        _ = τ.hom.app (op V₂) (P.obj.map (h₂ ≫ h₁).op y) := (hτ _ _).symm
        _ = τ.hom.app (op V₂) (σ.app (op V₂) (Fl.map k.op (α.app (op W) y₂'))) :=
            congrArg _ ey
        _ = T.obj.map k.op (ν.hom.app (op W) y₂') := hgenτ W k y₂'
    obtain ⟨S₃, hS₃, hs₃⟩ := heq y₁' y₂' k hT
    refine K.superset_covering (fun V₃ h₃ hh₃ => ?_) hS₃
    obtain ⟨W', p, k', hk', hp⟩ := hs₃ hh₃
    have e₃ : ∀ y₀ : F.obj.obj (op W),
        P.obj.map h₃.op (σ.app (op V₂) (Fl.map k.op (α.app (op W) y₀))) =
          σ.app (op V₃) (Fl.map k'.op (α.app (op W') (F.obj.map p.op y₀))) := by
      intro y₀
      calc P.obj.map h₃.op (σ.app (op V₂) (Fl.map k.op (α.app (op W) y₀)))
          = σ.app (op V₃) (Fl.map h₃.op (Fl.map k.op (α.app (op W) y₀))) := (hσ h₃ _).symm
        _ = σ.app (op V₃) (Fl.map (h₃ ≫ k).op (α.app (op W) y₀)) := by
            rw [op_comp, Fl.map_comp, types_comp_apply]
        _ = σ.app (op V₃) (Fl.map (k' ≫ u.map p).op (α.app (op W) y₀)) := by rw [hk']
        _ = σ.app (op V₃) (Fl.map k'.op (Fl.map (u.map p).op (α.app (op W) y₀))) := by
            rw [op_comp, Fl.map_comp, types_comp_apply]
        _ = _ := by rw [hα]
    change P.obj.map ((h₃ ≫ h₂) ≫ h₁).op x = P.obj.map ((h₃ ≫ h₂) ≫ h₁).op y
    calc P.obj.map ((h₃ ≫ h₂) ≫ h₁).op x = P.obj.map h₃.op (P.obj.map (h₂ ≫ h₁).op x) := by
          simp only [Category.assoc, op_comp, Functor.map_comp_apply]
      _ = P.obj.map h₃.op (P.obj.map (h₂ ≫ h₁).op y) := by rw [ex, ey, e₃, e₃, hp]
      _ = P.obj.map ((h₃ ≫ h₂) ≫ h₁).op y := by
          simp only [Category.assoc, op_comp, Functor.map_comp_apply]
  · -- local surjectivity
    obtain ⟨S, hS, hs⟩ := hgen t
    refine K.superset_covering (fun V' g hg => ?_) hS
    obtain ⟨W, k, y, hy⟩ := hs hg
    exact ⟨σ.app (op V') (Fl.map k.op (α.app (op W) y)), (hgenτ W k y).trans hy⟩

end HodgeAtoms
