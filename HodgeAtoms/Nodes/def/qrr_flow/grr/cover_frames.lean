module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_model
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "S₀" => Spec (CommRingCat.of ℂ)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck

/-- A specified family of finite locally free sheaves has coherent base change, rank r and a universal framed object on the test category. -/
def QrrFrames {C : Type 1} [Category.{0} C] (U : C ⥤ Scheme.{0}) (r : ℕ)
    (V : ∀ x, FiniteLocallyFreeSheaf (U.obj x)) : Prop :=
  ∃ t : ∀ {x y} (f : x ⟶ y), (Scheme.Modules.pullback (U.map f)).obj (V y).obj ≅ (V x).obj,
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

/-- The base change and universality conditions for frames of a prescribed family. -/
theorem qrrFrames_iff {C : Type 1} [Category.{0} C] (U : C ⥤ Scheme.{0}) (r : ℕ)
    (V : ∀ x, FiniteLocallyFreeSheaf (U.obj x)) : QrrFrames U r V ↔
  ∃ t : ∀ {x y} (f : x ⟶ y), (Scheme.Modules.pullback (U.map f)).obj (V y).obj ≅ (V x).obj,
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

/-- A full faithful change of tests surjective on objects preserves the specified framed family, with the same sheaf on each test. -/
theorem qrrFramesPrecomp {C D : Type 1} [Category.{0} C] [Category.{0} D]
    {U : C ⥤ Scheme.{0}} {r : ℕ} {V : ∀ x, FiniteLocallyFreeSheaf (U.obj x)}
    (h : QrrFrames U r V) (F : D ⥤ C) [F.Full] [F.Faithful] (hs : Function.Surjective F.obj)
    (U' : D ⥤ Scheme.{0}) (e : U' = F ⋙ U) :
    ∃ W : ∀ x, FiniteLocallyFreeSheaf (U'.obj x), QrrFrames U' r W ∧
      ∀ x, HEq (W x) (V (F.obj x)) := by
  subst U'
  refine ⟨fun x => V (F.obj x), ?_, fun x => HEq.rfl⟩
  obtain ⟨t, rank, tid, tc, y, a, φ, univ⟩ := h
  obtain ⟨w,rfl⟩ := hs y
  refine ⟨fun {_ _} f => t (F.map f), fun x => rank (F.obj x),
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

/-- Universal frames on slice tests give universal frames on absolute tests, retaining the given sheaf at every family over the slice. -/
theorem qrrFramesSlice {F : LocallyDiscrete (Over S₀)ᵒᵖ ⥤ᵖ Cat.{0, 1}} {r : ℕ}
    {V : ∀ x : F.CoGrothendieck, FiniteLocallyFreeSheaf x.base.left}
    (h : QrrFrames (forget F ⋙ Over.forget S₀) r V) :
    ∃ W : ∀ x : (sliceExtension F).CoGrothendieck, FiniteLocallyFreeSheaf x.base,
      QrrFrames (forget (sliceExtension F)) r W ∧
      ∀ (P : Over S₀) (η : F.obj ⟨op P⟩),
        W ⟨P.left,SliceExtension.mk (F := F) P.hom η⟩ = V ⟨P,η⟩ := by
  let c := sliceExtensionTotalComparison F
  have : c.IsEquivalence := sliceExtensionTotalComparison_isEquivalence F
  have hs : Function.Surjective c.obj := fun x => ⟨⟨x.base.left, ⟨x, rfl⟩⟩, rfl⟩
  have e : Pseudofunctor.CoGrothendieck.forget (sliceExtension F) =
      c ⋙ Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S₀ := by
    refine CategoryTheory.Functor.ext (fun x => x.fiber.2.symm) ?_
    intro x y f
    exact (HodgeAtoms.sliceExtensionTotalComparison_map_base_left F f).symm
  obtain ⟨W, hW, eq⟩ := qrrFramesPrecomp h c hs _ e
  refine ⟨W,hW,fun P η => ?_⟩
  exact eq_of_heq (eq ⟨P.left, SliceExtension.mk (F := F) P.hom η⟩)

end HodgeAtoms
