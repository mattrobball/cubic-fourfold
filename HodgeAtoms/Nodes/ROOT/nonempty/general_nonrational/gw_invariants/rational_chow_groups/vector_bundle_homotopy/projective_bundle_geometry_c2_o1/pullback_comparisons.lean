module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Identity
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal

public section


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- For an oplax monoidal functor with invertible unit comparison and `M ≅ 𝟙`, the map
`δ ≫ (f ⊗ 𝟙)` factors through `F(X ≅ X ⊗ M)⁻¹ ≫ f`. -/
theorem oplax_δ_tensor_unit_factor {C : Type*} {D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.OplaxMonoidal]
    [IsIso (Functor.OplaxMonoidal.η F)] {X M : C} (u : 𝟙_ C ≅ M) {L : D} (f : F.obj X ⟶ L) :
    ∃ k : L ⟶ L ⊗ F.obj M,
      Functor.OplaxMonoidal.δ F X M ≫ (f ⊗ₘ 𝟙 (F.obj M)) =
        F.map ((ρ_ X).symm ≪≫ MonoidalCategory.whiskerLeftIso X u).inv ≫ f ≫ k := by
  refine ⟨(ρ_ L).inv ≫ L ◁ (inv (Functor.OplaxMonoidal.η F) ≫ F.map u.hom), ?_⟩
  rw [← cancel_epi (F.map ((ρ_ X).symm ≪≫ MonoidalCategory.whiskerLeftIso X u).hom), ← Functor.map_comp_assoc,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have h : F.map (ρ_ X).inv ≫ Functor.OplaxMonoidal.δ F X (𝟙_ C) =
      (ρ_ (F.obj X)).inv ≫ F.obj X ◁ inv (Functor.OplaxMonoidal.η F) := by
    rw [Functor.OplaxMonoidal.right_unitality F X]
    simp [← MonoidalCategory.whiskerLeft_comp]
  simp only [Iso.trans_hom, Iso.symm_hom, MonoidalCategory.whiskerLeftIso_hom, Functor.map_comp, Category.assoc]
  rw [← Functor.OplaxMonoidal.δ_natural_right_assoc, MonoidalCategory.tensorHom_id,
    MonoidalCategory.whisker_exchange, reassoc_of% h, MonoidalCategory.whisker_exchange_assoc,
    ← MonoidalCategory.rightUnitor_inv_naturality_assoc, MonoidalCategory.whiskerLeft_comp]

/-- Pullback transport along a trivial equality is the identity. -/
theorem pullbackCongr_hom_app_self {X Y : Scheme.{u}} {g : X ⟶ Y} (e : g = g)
    (N : Y.Modules) : (Scheme.Modules.pullbackCongr e).hom.app N = 𝟙 _ := by
  simp [Scheme.Modules.pullbackCongr]

/-- The tensor comparison of pullbacks is compatible with replacing a morphism by an equal one. -/
theorem pullbackCongr_hom_app_comp_δ {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (M N : Y.Modules) :
    (Scheme.Modules.pullbackCongr h).hom.app (M ⊗ N) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) M N =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) M N ≫
        ((Scheme.Modules.pullbackCongr h).hom.app M ⊗ₘ
          (Scheme.Modules.pullbackCongr h).hom.app N) := by
  subst h
  simp [Scheme.Modules.pullbackCongr]

/-- The comparison `ι^* π^* ≅ π'^* j^*` of a commutative square commutes with the tensor
comparisons. -/
theorem pullbackCompIsoOfCommSq_δ {W Y Y' T : Scheme.{u}} {ι : W ⟶ Y} {π' : W ⟶ Y'}
    {π : Y ⟶ T} {j : Y' ⟶ T} (sq : CommSq ι π' π j) (M N : T.Modules) :
    (Scheme.Modules.pullback ι).map
          (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback π) M N) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ι) _ _ ≫
        ((Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app M ⊗ₘ
          (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app N) =
      (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app (M ⊗ N) ≫
        (Scheme.Modules.pullback π').map
          (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback j) M N) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback π') _ _ := by
  have h1 := pullbackComp_hom_app_comp_δ ι π M N
  have h2 := pullbackComp_hom_app_comp_δ π' j M N
  have h3 := pullbackCongr_hom_app_comp_δ sq.w M N
  have h4 : Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (π' ≫ j)) M N ≫
        ((Scheme.Modules.pullbackComp π' j).inv.app M ⊗ₘ
          (Scheme.Modules.pullbackComp π' j).inv.app N) =
      (Scheme.Modules.pullbackComp π' j).inv.app (M ⊗ N) ≫
        (Scheme.Modules.pullback π').map
          (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback j) M N) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback π') _ _ := by
    rw [← cancel_epi ((Scheme.Modules.pullbackComp π' j).hom.app (M ⊗ N)), reassoc_of% h2,
      Iso.hom_inv_id_app_assoc, MonoidalCategory.tensorHom_comp_tensorHom]
    simp
  simp only [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app,
    ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]
  erw [← reassoc_of% h1, ← reassoc_of% h3, h4]

/-- The square comparison `ι^* π^* ≅ π'^* j^*` written as its three constituents. -/
theorem pullbackCompIsoOfCommSq_hom_app_assoc {W Y Y' T : Scheme.{u}} {ι : W ⟶ Y}
    {π' : W ⟶ Y'} {π : Y ⟶ T} {j : Y' ⟶ T} (sq : CommSq ι π' π j) (M : T.Modules)
    {Z : W.Modules}
    (k : (Scheme.Modules.pullback π').obj ((Scheme.Modules.pullback j).obj M) ⟶ Z) :
    (Scheme.Modules.pullbackComp ι π).hom.app M ≫
        (Scheme.Modules.pullbackCongr sq.w).hom.app M ≫
        (Scheme.Modules.pullbackComp π' j).inv.app M ≫ k =
      (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app M ≫ k := by
  simp only [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Category.assoc]

/-- Composition of pullbacks with the identity, followed by the unit comparison. -/
theorem pullbackComp_id_inv_app_assoc {Y T : Scheme.{u}} (p : Y ⟶ T) {M N : T.Modules}
    (τpb : (Scheme.Modules.pullback (𝟙 T)).obj M ⟶ N) (τ : M ⟶ N)
    (hτ : τpb = (Scheme.Modules.pullbackId T).hom.app M ≫ τ) {Z : Y.Modules}
    (k : (Scheme.Modules.pullback p).obj N ⟶ Z) :
    (Scheme.Modules.pullbackComp p (𝟙 T)).inv.app M ≫ (Scheme.Modules.pullback p).map τpb ≫ k =
      (Scheme.Modules.pullbackCongr (Category.comp_id p)).hom.app M ≫
        (Scheme.Modules.pullback p).map τ ≫ k := by
  have hunit := Scheme.Modules.pseudofunctor_left_unitality_app p M
  have h0 : (Scheme.Modules.pullbackCongr (Category.comp_id p)).hom.app M =
      (Scheme.Modules.pullbackComp p (𝟙 T)).inv.app M ≫
        (Scheme.Modules.pullback p).map ((Scheme.Modules.pullbackId T).hom.app M) := by
    rw [hunit]
    have : ∀ {A B : Scheme.{u}} {a b : A ⟶ B} (e : a = b) (N : B.Modules),
        (Scheme.Modules.pullbackCongr e).hom.app N = eqToHom (by rw [e]) := by
      intro A B a b e N
      subst e
      simp [Scheme.Modules.pullbackCongr]
    exact this _ _
  subst hτ
  refine (congrArg (_ ≫ ·) ((congrArg (· ≫ k)
    ((Scheme.Modules.pullback p).map_comp _ _)).trans (Category.assoc _ _ _))).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h0.symm)

/-- Removing the identity from a base-change identity along `p ≫ 𝟙`. -/
theorem comp_eq_of_pullbackComp_id {Y T : Scheme.{u}} (p : Y ⟶ T) {M N : T.Modules}
    (τpb : (Scheme.Modules.pullback (𝟙 T)).obj M ⟶ N) (τ : M ⟶ N)
    (hτ : τpb = (Scheme.Modules.pullbackId T).hom.app M ≫ τ) {L L' : Y.Modules}
    (x : (Scheme.Modules.pullback (p ≫ 𝟙 T)).obj M ⟶ L)
    (s : (Scheme.Modules.pullback p).obj M ⟶ L)
    (hx : x = (Scheme.Modules.pullbackCongr (Category.comp_id p)).hom.app M ≫ s) (ψ : L ⟶ L')
    (k : (Scheme.Modules.pullback p).obj N ⟶ L')
    (h : x ≫ ψ = (Scheme.Modules.pullbackComp p (𝟙 T)).inv.app M ≫
      (Scheme.Modules.pullback p).map τpb ≫ k) :
    s ≫ ψ = (Scheme.Modules.pullback p).map τ ≫ k := by
  subst hx
  exact (cancel_epi ((Scheme.Modules.pullbackCongr (Category.comp_id p)).app M).hom).mp
    ((Category.assoc _ _ _).symm.trans (h.trans (pullbackComp_id_inv_app_assoc p τpb τ hτ k)))

/-- If `f` and `q` agree through `a` and `Ψ`, then any `g = a⁻¹ ≫ f ≫ k` factors through `q`. -/
theorem exists_comp_eq_of_quotient_iso {C : Type*} [Category C] {A B L L' Z : C}
    (a : A ≅ B) (f : A ⟶ L) (q : B ⟶ L') (Ψ : L ≅ L') (h : f ≫ Ψ.hom = a.hom ≫ q)
    (k : L ⟶ Z) (g : B ⟶ Z) (hg : g = a.inv ≫ f ≫ k) :
    ∃ h' : L' ⟶ Z, q ≫ h' = g := by
  refine ⟨Ψ.inv ≫ k, ?_⟩
  rw [hg, ← cancel_epi a.hom, ← reassoc_of% h, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]

/-- Compatibility of `δ ≫ (t ⊗ 𝟙)` with a square of oplax monoidal functors commuting up to
`σ`. -/
theorem oplax_δ_comp_square {A B C E : Type*} [Category A] [Category B] [Category C]
    [Category E] [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]
    [MonoidalCategory E] (F : B ⥤ E) [F.OplaxMonoidal] (G : A ⥤ B) [G.OplaxMonoidal]
    (G' : C ⥤ E) [G'.OplaxMonoidal] (J : A ⥤ C) [J.OplaxMonoidal]
    (σ : G ⋙ F ≅ J ⋙ G') (X M : A)
    (hσ : F.map (Functor.OplaxMonoidal.δ G X M) ≫
          Functor.OplaxMonoidal.δ F (G.obj X) (G.obj M) ≫ (σ.hom.app X ⊗ₘ σ.hom.app M) =
        σ.hom.app (X ⊗ M) ≫ G'.map (Functor.OplaxMonoidal.δ J X M) ≫
          Functor.OplaxMonoidal.δ G' (J.obj X) (J.obj M))
    {L : B} (t : G.obj X ⟶ L) [IsIso (Functor.OplaxMonoidal.δ F L (G.obj M))] {L' : E}
    (β : F.obj L ≅ L') (r : J.obj X ⟶ J.obj X) (hr : r = 𝟙 _) (t' : G'.obj (J.obj X) ⟶ L')
    (h : F.map t ≫ β.hom = σ.hom.app X ≫ G'.map r ≫ t') :
    ∃ Φ : F.obj (L ⊗ G.obj M) ≅ L' ⊗ G'.obj (J.obj M),
      F.map (Functor.OplaxMonoidal.δ G X M ≫ (t ⊗ₘ 𝟙 (G.obj M))) ≫ Φ.hom =
        σ.hom.app (X ⊗ M) ≫ G'.map (Functor.OplaxMonoidal.δ J X M) ≫
          Functor.OplaxMonoidal.δ G' (J.obj X) (J.obj M) ≫ (t' ⊗ₘ 𝟙 (G'.obj (J.obj M))) := by
  have h0 : F.map t ≫ β.hom = σ.hom.app X ≫ t' := by
    rw [h, hr, CategoryTheory.Functor.map_id]
    exact congrArg (_ ≫ ·) (Category.id_comp _)
  have h1 : (F.map t ⊗ₘ F.map (𝟙 (G.obj M))) ≫ (β.hom ⊗ₘ σ.hom.app M) =
      (σ.hom.app X ⊗ₘ σ.hom.app M) ≫ (t' ⊗ₘ 𝟙 (G'.obj (J.obj M))) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      CategoryTheory.Functor.map_id, Category.id_comp, h0]
    exact congrArg (_ ⊗ₘ ·) (Category.comp_id _).symm
  refine ⟨asIso (Functor.OplaxMonoidal.δ F L (G.obj M)) ≪≫
    MonoidalCategory.tensorIso β (σ.app M), ?_⟩
  simp only [Iso.trans_hom, asIso_hom, MonoidalCategory.tensorIso_hom, Iso.app_hom]
  rw [Functor.map_comp, Category.assoc, ← Functor.OplaxMonoidal.δ_natural_assoc]
  erw [h1, reassoc_of% hσ]

/-- Assembling a factorization of `f` through `q` from a factorization after an isomorphism. -/
theorem exists_comp_eq_of_comp_iso {C : Type*} [Category C] {A Q B B' L P Z : C}
    (q : A ⟶ Q) (γ : Q ⟶ L) (s : A ⟶ B) (w : B ⟶ B') (q' : B' ⟶ L) (h' : L ⟶ P) (d : B' ⟶ P)
    (f : A ⟶ Z) (Φ : Z ≅ P) (hγ : q ≫ γ = s ≫ w ≫ q') (hh : q' ≫ h' = d)
    (hf : f ≫ Φ.hom = s ≫ w ≫ d) : ∃ h : Q ⟶ Z, q ≫ h = f := by
  refine ⟨γ ≫ h' ≫ Φ.inv, ?_⟩
  subst hh
  apply (cancel_mono Φ.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hf, reassoc_of% hγ]


end HodgeAtoms.Stack
