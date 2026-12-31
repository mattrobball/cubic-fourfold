module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.frames
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)

/-- A rank r family of vector bundles on test schemes with coherent pullback and a universal framed object over the complex numbers. -/
def HasFineFrames {C : Type 1} [Category.{0} C] (U : C ⥤ Scheme.{0}) (r : ℕ) : Prop :=
  ∃ (V : ∀ x, FiniteLocallyFreeSheaf (U.obj x))
    (t : ∀ {x y} (f : x ⟶ y), (Scheme.Modules.pullback (U.map f)).obj (V y).obj ≅ (V x).obj),
    (∀ x (p : U.obj x), (V x).rank p = r) ∧
    (∀ x, (t (𝟙 x)).hom = eqToHom (by rw [U.map_id]) ≫
      (Scheme.Modules.pullbackId (U.obj x)).hom.app (V x).obj) ∧
    (∀ {x y z} (f : x ⟶ y) (g : y ⟶ z),
      (Scheme.Modules.pullback (U.map f)).map (t g).hom ≫ (t f).hom =
        (Scheme.Modules.pullbackComp (U.map f) (U.map g)).hom.app (V z).obj ≫
        eqToHom (by rw [U.map_comp]) ≫ (t (f ≫ g)).hom) ∧
    ∃ (y : C) (_ : U.obj y ⟶ S₀)
      (φ : SheafOfModules.free (R := (U.obj y).ringCatSheaf) (ULift.{0} (Fin r)) ≅ (V y).obj),
      ∀ (x : C) (ψ : SheafOfModules.free (R := (U.obj x).ringCatSheaf) (ULift.{0} (Fin r)) ≅ (V x).obj),
        ∃! f : x ⟶ y, (SheafOfModules.pullbackObjFreeIso (U.map f).toRingCatSheafHom
          (ULift.{0} (Fin r))).symm ≪≫ (Scheme.Modules.pullback (U.map f)).mapIso φ ≪≫ t f = ψ

/-- The transition equations and universal property characterizing a family with a universal frame. -/
theorem hasFineFrames_iff {C : Type 1} [Category.{0} C] (U : C ⥤ Scheme.{0}) (r : ℕ) :
    HasFineFrames U r ↔
  ∃ (V : ∀ x, FiniteLocallyFreeSheaf (U.obj x))
    (t : ∀ {x y} (f : x ⟶ y), (Scheme.Modules.pullback (U.map f)).obj (V y).obj ≅ (V x).obj),
    (∀ x (p : U.obj x), (V x).rank p = r) ∧
    (∀ x, (t (𝟙 x)).hom = eqToHom (by rw [U.map_id]) ≫
      (Scheme.Modules.pullbackId (U.obj x)).hom.app (V x).obj) ∧
    (∀ {x y z} (f : x ⟶ y) (g : y ⟶ z),
      (Scheme.Modules.pullback (U.map f)).map (t g).hom ≫ (t f).hom =
        (Scheme.Modules.pullbackComp (U.map f) (U.map g)).hom.app (V z).obj ≫
        eqToHom (by rw [U.map_comp]) ≫ (t (f ≫ g)).hom) ∧
    ∃ (y : C) (_ : U.obj y ⟶ S₀)
      (φ : SheafOfModules.free (R := (U.obj y).ringCatSheaf) (ULift.{0} (Fin r)) ≅ (V y).obj),
      ∀ (x : C) (ψ : SheafOfModules.free (R := (U.obj x).ringCatSheaf) (ULift.{0} (Fin r)) ≅ (V x).obj),
        ∃! f : x ⟶ y, (SheafOfModules.pullbackObjFreeIso (U.map f).toRingCatSheafHom
          (ULift.{0} (Fin r))).symm ≪≫ (Scheme.Modules.pullback (U.map f)).mapIso φ ≪≫ t f = ψ := Iff.rfl

/-- A full faithful change of test category surjective on objects preserves universal frames. -/
theorem HasFineFrames.precomp {C D : Type 1} [Category.{0} C] [Category.{0} D]
    {U : C ⥤ Scheme.{0}} {r : ℕ} (h : HasFineFrames U r)
    (F : D ⥤ C) [F.Full] [F.Faithful] (hs : Function.Surjective F.obj) :
    HasFineFrames (F ⋙ U) r := by
  obtain ⟨V, t, rank, tid, tc, y, a, φ, univ⟩ := h
  obtain ⟨w,rfl⟩ := hs y
  refine ⟨fun x => V (F.obj x), fun {_ _} f => t (F.map f), fun x => rank (F.obj x),
    ?_, ?_, w, a, φ, ?_⟩
  · intro x
    dsimp only [Functor.comp_map, Functor.comp_obj]
    have aux (f : F.obj x ⟶ F.obj x) (h : f = 𝟙 _) :
        (t f).hom = eqToHom (by rw [h, U.map_id]) ≫
          (Scheme.Modules.pullbackId (U.obj (F.obj x))).hom.app (V (F.obj x)).obj := by
      subst f
      exact tid _
    exact aux _ (F.map_id x)
  · intro x y z f g
    dsimp only [Functor.comp_map, Functor.comp_obj]
    have aux (k : F.obj x ⟶ F.obj z) (h : k = F.map f ≫ F.map g) :
        (Scheme.Modules.pullback (U.map (F.map f))).map (t (F.map g)).hom ≫ (t (F.map f)).hom =
          (Scheme.Modules.pullbackComp (U.map (F.map f)) (U.map (F.map g))).hom.app (V (F.obj z)).obj ≫
          eqToHom (by rw [h, U.map_comp]) ≫ (t k).hom := by
      subst k
      exact tc _ _
    exact aux _ (F.map_comp f g)
  · intro x ψ
    obtain ⟨f,hf,hu⟩ := univ (F.obj x) ψ
    obtain ⟨g,rfl⟩ := F.map_surjective f
    exact ⟨g, hf, fun k hk => F.map_injective (hu _ hk)⟩

end HodgeAtoms.Stack
