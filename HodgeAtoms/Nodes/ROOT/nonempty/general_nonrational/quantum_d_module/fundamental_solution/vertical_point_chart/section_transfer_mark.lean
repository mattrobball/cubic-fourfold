module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_point_chart.section_family

public section
open CategoryTheory Opposite

universe w v u

namespace HodgeAtoms.Stack

variable {S : Type u} [Category.{v} S] {M U M₀ U₀ : Type*} [Category* M] [Category* U]
  [Category* M₀] [Category* U₀]

/-- The comparison of a marking with a section of the presentation is transported along
equivalences, with its value on the objects which come from the first presentation. -/
theorem SectionFamily.exists_transfer_mark {P₀ : U₀ ⥤ M₀} {b₀ : M₀ ⥤ S}
    {Φ₀ : M₀ ⥤ Sᵒᵖ ⥤ Type v} {p₀ : Φ₀ ⟶ b₀ ⋙ yoneda} (F₀ : SectionFamily P₀ b₀ Φ₀ p₀)
    {P : U ⥤ M} {b : M ⥤ S} {Φ : M ⥤ Sᵒᵖ ⥤ Type v} {p : Φ ⟶ b ⋙ yoneda}
    (F : SectionFamily P b Φ p) (A : M₀ ⥤ M) (B : U₀ ⥤ U) [A.IsEquivalence]
    (θ : B ⋙ P ≅ P₀ ⋙ A) (β : A ⋙ b ≅ b₀) (ψ : A ⋙ Φ ≅ Φ₀)
    (hF : ∀ v, F.sec (B.obj v) ≫ Φ.map (θ.hom.app v) ≫ ψ.hom.app (P₀.obj v) =
      yoneda.map (b.map (θ.hom.app v) ≫ β.hom.app (P₀.obj v)) ≫ F₀.sec v)
    (N₀ : M₀ ⥤ U₀) (κ₀ : N₀ ⋙ P₀ ⟶ 𝟭 M₀) (m₀ : b₀ ⋙ yoneda ⟶ Φ₀)
    (h₀ : ∀ z, F₀.sec (N₀.obj z) ≫ Φ₀.map (κ₀.app z) =
      yoneda.map (b₀.map (κ₀.app z)) ≫ m₀.app z)
    (Sig : M ⥤ U) (s : A ⋙ Sig ≅ N₀ ⋙ B) (m : b ⋙ yoneda ⟶ Φ)
    (hm : ∀ z, m.app (A.obj z) ≫ ψ.hom.app z = yoneda.map (β.hom.app z) ≫ m₀.app z) :
    ∃ κ : Sig ⋙ P ⟶ 𝟭 M,
      (∀ z, F.sec (Sig.obj z) ≫ Φ.map (κ.app z) = yoneda.map (b.map (κ.app z)) ≫ m.app z) ∧
      ∀ z, κ.app (A.obj z) =
        P.map (s.hom.app z) ≫ θ.hom.app (N₀.obj z) ≫ A.map (κ₀.app z) := by
  let k0 : ∀ z₀ : M₀, P.obj (Sig.obj (A.obj z₀)) ⟶ A.obj z₀ :=
    fun z₀ => P.map (s.hom.app z₀) ≫ θ.hom.app (N₀.obj z₀) ≫ A.map (κ₀.app z₀)
  have hk0 : ∀ z₀, k0 z₀ =
      P.map (s.hom.app z₀) ≫ θ.hom.app (N₀.obj z₀) ≫ A.map (κ₀.app z₀) := fun z₀ => rfl
  have hk0nat : ∀ {z₀ z₁ : M₀} (f : z₀ ⟶ z₁),
      P.map (Sig.map (A.map f)) ≫ k0 z₁ = k0 z₀ ≫ A.map f := by
    intro z₀ z₁ f
    have hs : Sig.map (A.map f) ≫ s.hom.app z₁ = s.hom.app z₀ ≫ B.map (N₀.map f) := by
      have h := s.hom.naturality f
      simpa only [Functor.comp_map] using h
    have hθ : P.map (B.map (N₀.map f)) ≫ θ.hom.app (N₀.obj z₁) =
        θ.hom.app (N₀.obj z₀) ≫ A.map (P₀.map (N₀.map f)) := by
      have h := θ.hom.naturality (N₀.map f)
      simpa only [Functor.comp_map] using h
    have hκ : P₀.map (N₀.map f) ≫ κ₀.app z₁ = κ₀.app z₀ ≫ f := by
      have h := κ₀.naturality f
      simpa only [Functor.comp_map, Functor.id_map] using h
    calc P.map (Sig.map (A.map f)) ≫ k0 z₁
        = P.map (Sig.map (A.map f) ≫ s.hom.app z₁) ≫ θ.hom.app (N₀.obj z₁) ≫
            A.map (κ₀.app z₁) := by
          rw [hk0 z₁, ← P.map_comp_assoc]
      _ = P.map (s.hom.app z₀ ≫ B.map (N₀.map f)) ≫ θ.hom.app (N₀.obj z₁) ≫
            A.map (κ₀.app z₁) := by
          rw [hs]
      _ = P.map (s.hom.app z₀) ≫ P.map (B.map (N₀.map f)) ≫ θ.hom.app (N₀.obj z₁) ≫
            A.map (κ₀.app z₁) := by
          rw [P.map_comp_assoc]
      _ = P.map (s.hom.app z₀) ≫ θ.hom.app (N₀.obj z₀) ≫ A.map (P₀.map (N₀.map f)) ≫
            A.map (κ₀.app z₁) := by
          rw [reassoc_of% hθ]
      _ = P.map (s.hom.app z₀) ≫ θ.hom.app (N₀.obj z₀) ≫
            A.map (P₀.map (N₀.map f) ≫ κ₀.app z₁) := by
          rw [← A.map_comp]
      _ = P.map (s.hom.app z₀) ≫ θ.hom.app (N₀.obj z₀) ≫ A.map (κ₀.app z₀ ≫ f) := by
          rw [hκ]
      _ = P.map (s.hom.app z₀) ≫ θ.hom.app (N₀.obj z₀) ≫ A.map (κ₀.app z₀) ≫ A.map f := by
          rw [A.map_comp]
      _ = k0 z₀ ≫ A.map f := by
          simp only [hk0 z₀, Category.assoc]
  let κc : ∀ z : M, P.obj (Sig.obj z) ⟶ z :=
    fun z => P.map (Sig.map (A.objObjPreimageIso z).inv) ≫ k0 (A.objPreimage z) ≫
      (A.objObjPreimageIso z).hom
  have hκc : ∀ z, κc z = P.map (Sig.map (A.objObjPreimageIso z).inv) ≫
      k0 (A.objPreimage z) ≫ (A.objObjPreimageIso z).hom := fun z => rfl
  have hκnat : ∀ {z z' : M} (f : z ⟶ z'), P.map (Sig.map f) ≫ κc z' = κc z ≫ f := by
    intro z z' f
    obtain ⟨g, hg⟩ := Functor.Full.map_surjective (F := A)
      ((A.objObjPreimageIso z).hom ≫ f ≫ (A.objObjPreimageIso z').inv)
    have hkn := hk0nat g
    rw [hg] at hkn
    have h3 : P.map (Sig.map (f ≫ (A.objObjPreimageIso z').inv)) ≫ k0 (A.objPreimage z') =
        P.map (Sig.map (A.objObjPreimageIso z).inv) ≫
          (k0 (A.objPreimage z) ≫ (A.objObjPreimageIso z).hom ≫ f ≫
            (A.objObjPreimageIso z').inv) := by
      have hpre := congrArg (fun t => P.map (Sig.map (A.objObjPreimageIso z).inv) ≫ t) hkn
      simpa only [← Category.assoc, ← P.map_comp, ← Sig.map_comp, Iso.inv_hom_id,
        Functor.map_id, Category.id_comp] using hpre
    calc P.map (Sig.map f) ≫ κc z'
        = P.map (Sig.map (f ≫ (A.objObjPreimageIso z').inv)) ≫ k0 (A.objPreimage z') ≫
            (A.objObjPreimageIso z').hom := by
          rw [hκc z']
          simp only [← Category.assoc, ← P.map_comp, ← Sig.map_comp]
      _ = P.map (Sig.map (A.objObjPreimageIso z).inv) ≫ k0 (A.objPreimage z) ≫
            (A.objObjPreimageIso z).hom ≫ f ≫ (A.objObjPreimageIso z').inv ≫
            (A.objObjPreimageIso z').hom := by
          rw [reassoc_of% h3]
      _ = κc z ≫ f := by
          rw [hκc z]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hκA : ∀ z₀, κc (A.obj z₀) = k0 z₀ := by
    intro z₀
    obtain ⟨g, hg⟩ := Functor.Full.map_surjective (F := A) (A.objObjPreimageIso (A.obj z₀)).hom
    have hkn := hk0nat g
    rw [hg] at hkn
    have hpre := congrArg
      (fun t => P.map (Sig.map (A.objObjPreimageIso (A.obj z₀)).inv) ≫ t) hkn
    simp only [← Category.assoc, ← P.map_comp, ← Sig.map_comp, Iso.inv_hom_id,
      Functor.map_id, Category.id_comp] at hpre
    rw [hκc (A.obj z₀)]
    simp only [← Category.assoc]
    exact hpre.symm
  have heqA : ∀ z₀, F.sec (Sig.obj (A.obj z₀)) ≫ Φ.map (k0 z₀) =
      yoneda.map (b.map (k0 z₀)) ≫ m.app (A.obj z₀) := by
    intro z₀
    have hψκ : Φ.map (A.map (κ₀.app z₀)) ≫ ψ.hom.app z₀ =
        ψ.hom.app (P₀.obj (N₀.obj z₀)) ≫ Φ₀.map (κ₀.app z₀) := by
      have h := ψ.hom.naturality (κ₀.app z₀)
      simpa only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] using h
    have hβκ : b.map (A.map (κ₀.app z₀)) ≫ β.hom.app z₀ =
        β.hom.app (P₀.obj (N₀.obj z₀)) ≫ b₀.map (κ₀.app z₀) := by
      have h := β.hom.naturality (κ₀.app z₀)
      simpa only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] using h
    have key : b.map (k0 z₀) ≫ β.hom.app z₀ =
        b.map (P.map (s.hom.app z₀)) ≫
          (b.map (θ.hom.app (N₀.obj z₀)) ≫ β.hom.app (P₀.obj (N₀.obj z₀))) ≫
          b₀.map (κ₀.app z₀) := by
      rw [hk0 z₀]
      simp only [Functor.map_comp, Category.assoc]
      rw [hβκ]
    apply (cancel_mono (ψ.hom.app z₀)).mp
    calc (F.sec (Sig.obj (A.obj z₀)) ≫ Φ.map (k0 z₀)) ≫ ψ.hom.app z₀
        = F.sec (Sig.obj (A.obj z₀)) ≫ Φ.map (P.map (s.hom.app z₀)) ≫
            Φ.map (θ.hom.app (N₀.obj z₀)) ≫ Φ.map (A.map (κ₀.app z₀)) ≫ ψ.hom.app z₀ := by
          rw [hk0 z₀]
          simp only [Functor.map_comp, Category.assoc]
      _ = yoneda.map (b.map (P.map (s.hom.app z₀))) ≫ F.sec (B.obj (N₀.obj z₀)) ≫
            Φ.map (θ.hom.app (N₀.obj z₀)) ≫ Φ.map (A.map (κ₀.app z₀)) ≫ ψ.hom.app z₀ := by
          rw [reassoc_of% F.nat (s.hom.app z₀)]
      _ = yoneda.map (b.map (P.map (s.hom.app z₀))) ≫ F.sec (B.obj (N₀.obj z₀)) ≫
            Φ.map (θ.hom.app (N₀.obj z₀)) ≫ ψ.hom.app (P₀.obj (N₀.obj z₀)) ≫
            Φ₀.map (κ₀.app z₀) := by
          rw [hψκ]
      _ = yoneda.map (b.map (P.map (s.hom.app z₀))) ≫
            yoneda.map (b.map (θ.hom.app (N₀.obj z₀)) ≫ β.hom.app (P₀.obj (N₀.obj z₀))) ≫
            F₀.sec (N₀.obj z₀) ≫ Φ₀.map (κ₀.app z₀) := by
          rw [reassoc_of% hF (N₀.obj z₀)]
      _ = yoneda.map (b.map (P.map (s.hom.app z₀))) ≫
            yoneda.map (b.map (θ.hom.app (N₀.obj z₀)) ≫ β.hom.app (P₀.obj (N₀.obj z₀))) ≫
            yoneda.map (b₀.map (κ₀.app z₀)) ≫ m₀.app z₀ := by
          rw [h₀ z₀]
      _ = yoneda.map (b.map (P.map (s.hom.app z₀)) ≫
            (b.map (θ.hom.app (N₀.obj z₀)) ≫ β.hom.app (P₀.obj (N₀.obj z₀))) ≫
            b₀.map (κ₀.app z₀)) ≫ m₀.app z₀ := by
          rw [← yoneda.map_comp_assoc, ← yoneda.map_comp_assoc]
          simp only [Category.assoc]
      _ = yoneda.map (b.map (k0 z₀) ≫ β.hom.app z₀) ≫ m₀.app z₀ := by
          rw [← key]
      _ = yoneda.map (b.map (k0 z₀)) ≫ yoneda.map (β.hom.app z₀) ≫ m₀.app z₀ := by
          rw [yoneda.map_comp]
          simp only [Category.assoc]
      _ = (yoneda.map (b.map (k0 z₀)) ≫ m.app (A.obj z₀)) ≫ ψ.hom.app z₀ := by
          rw [← hm z₀]
          simp only [Category.assoc]
  have heq : ∀ z, F.sec (Sig.obj z) ≫ Φ.map (κc z) =
      yoneda.map (b.map (κc z)) ≫ m.app z := by
    intro z
    have hmnat : yoneda.map (b.map (A.objObjPreimageIso z).hom) ≫ m.app z =
        m.app (A.obj (A.objPreimage z)) ≫ Φ.map (A.objObjPreimageIso z).hom := by
      have h := m.naturality (A.objObjPreimageIso z).hom
      simpa only [Functor.comp_map] using h
    calc F.sec (Sig.obj z) ≫ Φ.map (κc z)
        = yoneda.map (b.map (P.map (Sig.map (A.objObjPreimageIso z).inv))) ≫
            F.sec (Sig.obj (A.obj (A.objPreimage z))) ≫ Φ.map (k0 (A.objPreimage z)) ≫
            Φ.map (A.objObjPreimageIso z).hom := by
          rw [hκc z]
          simp only [Functor.map_comp]
          rw [reassoc_of% F.nat (Sig.map (A.objObjPreimageIso z).inv)]
      _ = yoneda.map (b.map (P.map (Sig.map (A.objObjPreimageIso z).inv))) ≫
            yoneda.map (b.map (k0 (A.objPreimage z))) ≫
            m.app (A.obj (A.objPreimage z)) ≫ Φ.map (A.objObjPreimageIso z).hom := by
          rw [reassoc_of% heqA (A.objPreimage z)]
      _ = yoneda.map (b.map (κc z)) ≫ m.app z := by
          rw [hκc z]
          simp only [Functor.map_comp, Category.assoc]
          rw [← hmnat]
  refine ⟨{ app := κc, naturality := ?_ }, ?_, ?_⟩
  · intro X Y f
    show P.map (Sig.map f) ≫ κc Y = κc X ≫ f
    exact hκnat f
  · intro z
    show F.sec (Sig.obj z) ≫ Φ.map (κc z) = yoneda.map (b.map (κc z)) ≫ m.app z
    exact heq z
  · intro z₀
    show κc (A.obj z₀) =
      P.map (s.hom.app z₀) ≫ θ.hom.app (N₀.obj z₀) ≫ A.map (κ₀.app z₀)
    rw [hκA z₀, hk0 z₀]

end HodgeAtoms.Stack
