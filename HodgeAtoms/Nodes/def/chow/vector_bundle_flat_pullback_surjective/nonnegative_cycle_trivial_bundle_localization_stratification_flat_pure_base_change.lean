module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import Mathlib.CategoryTheory.Groupoid
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.is_representable_with_postcomp_of_equivalence_data

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The pasting comparison from `twoFiberProduct sq.snd t` to
`twoFiberProduct f (t ≫ g)` induced by a 2-cartesian square `sq`: on objects it sends
`(x, y, ι)` to `(sq.fst x, y, sq.comm x ≫ g ι)`. -/
private noncomputable def pastingMap {F G H : SchPseudofunctor.{u}} {f : F ⟶ G} {g : H ⟶ G}
    (sq : TwoCartesianSquare f g) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans H) :
    TauCeti.Stack.twoFiberProduct.{u + 1, u} sq.snd t ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f (t.vcomp g) :=
  TauCeti.Stack.twoFiberProduct.lift f (t.vcomp g)
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} sq.snd t ≫ sq.fst)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} sq.snd t)
    ((α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso _ sq.comm ≪≫ (α_ _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} sq.snd t) g ≪≫
      (α_ _ _ _))

set_option backward.isDefEq.respectTransparency false in
/-- The pasting comparison of a 2-cartesian square is an equivalence on every fibre:
faithfulness and fullness come from the comparison functor of `sq` being an equivalence,
and essential surjectivity from the same. -/
private theorem pastingMap_isEquivalence {F G H : SchPseudofunctor.{u}} {f : F ⟶ G} {g : H ⟶ G}
    (sq : TwoCartesianSquare f g) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans H) (b : Scheme.{u}ᵒᵖ) :
    ((pastingMap sq t).app ⟨b⟩).toFunctor.IsEquivalence := by
  let C : sq.apex.obj ⟨b⟩ ⥤
      CategoricalPullback (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor :=
    (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor (sq.apex.obj ⟨b⟩)).obj
      ({ fst := (sq.fst.app ⟨b⟩).toFunctor
         snd := (sq.snd.app ⟨b⟩).toFunctor
         iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sq.comm ⟨b⟩) } :
        CategoricalPullback.CatCommSqOver (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor
          (sq.apex.obj ⟨b⟩))
  haveI : C.IsEquivalence := sq.isEquivalence b
  let commIso : ∀ x : sq.apex.obj ⟨b⟩,
      (f.app ⟨b⟩).toFunctor.obj ((sq.fst.app ⟨b⟩).toFunctor.obj x) ≅
        (g.app ⟨b⟩).toFunctor.obj ((sq.snd.app ⟨b⟩).toFunctor.obj x) := fun x =>
    ⟨(sq.comm.hom.as.app ⟨b⟩).toNatTrans.app x, (sq.comm.inv.as.app ⟨b⟩).toNatTrans.app x,
     congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app x) sq.comm.hom_inv_id,
     congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app x) sq.comm.inv_hom_id⟩
  have hCiso : ∀ x : sq.apex.obj ⟨b⟩, (C.obj x).iso.hom = (commIso x).hom := by
    intro x
    simp only [C, commIso,
      CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_obj_iso_hom,
      Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  have htg : ∀ {y y' : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩} (φ : y ⟶ y'),
      ((t.vcomp g).app ⟨b⟩).toFunctor.map φ =
        (g.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map φ) := fun φ => rfl
  have hΦiso : ∀ k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} sq.snd t).obj ⟨b⟩,
      (((pastingMap sq t).app ⟨b⟩).toFunctor.obj k).iso.hom =
        (commIso k.fst).hom ≫ (g.app ⟨b⟩).toFunctor.map k.iso.hom := by
    intro k
    change ((TauCeti.Stack.twoFiberProduct.liftApp f (t.vcomp g) _ _ _ ⟨b⟩).obj k).iso.hom = _
    rw [TauCeti.Stack.twoFiberProduct.liftApp_obj_iso, TauCeti.Stack.twoFiberProduct.liftIso_hom]
    simp [commIso, TauCeti.Stack.twoFiberProduct.fst, CategoricalPullback.π₁]
  refine ⟨?_, ?_, ?_⟩
  · -- Faithful: a morphism in the fibre is determined by its two components.
    refine ⟨?_⟩
    intro X Y φ ψ h
    have h2 : φ.snd = ψ.snd := by
      change (TauCeti.Stack.twoFiberProduct.liftApp f (t.vcomp g) _ _ _ ⟨b⟩).map φ =
        (TauCeti.Stack.twoFiberProduct.liftApp f (t.vcomp g) _ _ _ ⟨b⟩).map ψ at h
      have hh := congrArg (fun m => CategoricalPullback.Hom.snd m) h
      change ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} sq.snd t).app ⟨b⟩).toFunctor.map φ =
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} sq.snd t).app ⟨b⟩).toFunctor.map ψ at hh
      erw [TauCeti.Stack.twoFiberProduct.snd_app_toFunctor,
        CategoricalPullback.π₂_map, CategoricalPullback.π₂_map] at hh
      exact hh
    have h1 : (sq.fst.app ⟨b⟩).toFunctor.map φ.fst =
        (sq.fst.app ⟨b⟩).toFunctor.map ψ.fst :=
      congrArg CategoricalPullback.Hom.fst h
    have hsnd : (sq.snd.app ⟨b⟩).toFunctor.map φ.fst =
        (sq.snd.app ⟨b⟩).toFunctor.map ψ.fst := by
      apply (cancel_mono Y.iso.hom).mp
      calc (sq.snd.app ⟨b⟩).toFunctor.map φ.fst ≫ Y.iso.hom
          = X.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map φ.snd := φ.w
        _ = X.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map ψ.snd := by rw [h2]
        _ = (sq.snd.app ⟨b⟩).toFunctor.map ψ.fst ≫ Y.iso.hom := ψ.w.symm
    have hfst : φ.fst = ψ.fst := by
      apply Functor.Faithful.map_injective (F := C)
      apply CategoricalPullback.hom_ext
      · exact h1
      · exact hsnd
    apply CategoricalPullback.hom_ext
    · exact hfst
    · exact h2
  · -- Full: the preimage morphism comes from fullness of the comparison functor.
    refine ⟨?_⟩
    intro X Y ψ
    have hψw := ψ.w
    rw [hΦiso, hΦiso, htg] at hψw
    have hθ : (f.app ⟨b⟩).toFunctor.map ψ.fst ≫ (C.obj Y.fst).iso.hom =
        (C.obj X.fst).iso.hom ≫
          (g.app ⟨b⟩).toFunctor.map
            (X.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map ψ.snd ≫ Y.iso.inv) := by
      rw [hCiso, hCiso]
      apply (cancel_mono ((g.app ⟨b⟩).toFunctor.map Y.iso.hom)).mp
      simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_map, Category.comp_id] at *
      exact hψw
    obtain ⟨φfst, hφfst⟩ := Functor.Full.map_surjective (F := C)
      (⟨ψ.fst, X.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map ψ.snd ≫ Y.iso.inv, hθ⟩ :
        C.obj X.fst ⟶ C.obj Y.fst)
    have hfstφ : (sq.fst.app ⟨b⟩).toFunctor.map φfst = ψ.fst :=
      congrArg CategoricalPullback.Hom.fst hφfst
    have hsndφ : (sq.snd.app ⟨b⟩).toFunctor.map φfst =
        X.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map ψ.snd ≫ Y.iso.inv :=
      congrArg CategoricalPullback.Hom.snd hφfst
    refine ⟨⟨φfst, ψ.snd, ?_⟩, ?_⟩
    · rw [hsndφ]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · apply CategoricalPullback.hom_ext
      · exact hfstφ
      · rfl
  · -- Essentially surjective: essential surjectivity of the comparison functor.
    refine ⟨?_⟩
    intro z
    obtain ⟨x, ⟨η⟩⟩ := Functor.EssSurj.mem_essImage C
      (⟨z.fst, (t.app ⟨b⟩).toFunctor.obj z.snd, z.iso⟩ :
        CategoricalPullback (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor)
    refine ⟨⟨x, z.snd, (CategoricalPullback.π₂ _ _).mapIso η⟩, ⟨?_⟩⟩
    refine CategoricalPullback.mkIso (x := ((pastingMap sq t).app ⟨b⟩).toFunctor.obj
        ⟨x, z.snd, (CategoricalPullback.π₂ _ _).mapIso η⟩) (y := z) ?_ (Iso.refl z.snd) ?_
    · have e : (sq.fst.app ⟨b⟩).toFunctor.obj x ≅ z.fst :=
        (CategoricalPullback.π₁ _ _).mapIso η
      change (sq.fst.app ⟨b⟩).toFunctor.obj x ≅ z.fst
      exact e
    ·
      have hηw := η.hom.w
      rw [hCiso] at hηw
      rw [hΦiso]
      simp only [id_eq, Functor.mapIso_hom, CategoricalPullback.π₁_map,
        CategoricalPullback.π₂_map, Iso.refl_hom, htg]
      erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
      exact hηw

/-- The inverse pasting comparison from `twoFiberProduct f (t ≫ g)` to
`twoFiberProduct sq.snd t`, from the bicategory equivalence induced by the pasting
comparison being a fibrewise equivalence. -/
private noncomputable def pastingInv {F G H : SchPseudofunctor.{u}} {f : F ⟶ G} {g : H ⟶ G}
    (sq : TwoCartesianSquare f g) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans H) :
    TauCeti.Stack.twoFiberProduct.{u + 1, u} f (t.vcomp g) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} sq.snd t := by
  haveI : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((pastingMap sq t).app a).toFunctor.IsEquivalence :=
    fun ⟨b⟩ => pastingMap_isEquivalence sq t b
  exact (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence (pastingMap sq t)).inv

/-- Postcomposing a representable atlas along the pasting comparison stays representable
with the same property: the pasting comparison is fibrewise fully faithful and has the
inverse pasting comparison as a section. -/
private theorem pastingMap_rep_comp {F G H : SchPseudofunctor.{u}} {f : F ⟶ G} {g : H ⟶ G}
    (sq : TwoCartesianSquare f g) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans H)
    {P : BaseHomProperty.{u}} {V : Scheme.{u}}
    (q : (schemeStack V).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} sq.snd t))
    (hq : IsRepresentableWith P q) :
    IsRepresentableWith P (q ≫ pastingMap sq t) := by
  haveI : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((pastingMap sq t).app a).toFunctor.IsEquivalence :=
    fun ⟨b⟩ => pastingMap_isEquivalence sq t b
  exact isRepresentableWith_postcomp_of_equivalenceData hq (pastingMap sq t)
    (pastingInv sq t) (pastingMap sq t).equivalenceOfIsEquivalence.unit.symm
    (pastingMap sq t).equivalenceOfIsEquivalence.counit

/-- Pulling a representable atlas back along the inverse pasting comparison stays
representable with the same property: the pasting comparison is fibrewise fully faithful,
and the inverse pasting comparison followed by it is the identity. -/
private theorem pastingMap_rep_of_comp {F G H : SchPseudofunctor.{u}} {f : F ⟶ G} {g : H ⟶ G}
    (sq : TwoCartesianSquare f g) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans H)
    {P : BaseHomProperty.{u}} {V : Scheme.{u}}
    (q' : (schemeStack V).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (t.vcomp g)))
    (hq' : IsRepresentableWith P q') :
    IsRepresentableWith P (q' ≫ pastingInv sq t) := by
  haveI : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((pastingMap sq t).app a).toFunctor.IsEquivalence :=
    fun ⟨b⟩ => pastingMap_isEquivalence sq t b
  exact isRepresentableWith_postcomp_of_equivalenceData hq' (pastingInv sq t)
    (pastingMap sq t) (pastingMap sq t).equivalenceOfIsEquivalence.counit
    (pastingMap sq t).equivalenceOfIsEquivalence.unit.symm

/-- In a 2-cartesian square of pseudofunctors on schemes, flatness and pure
relative dimension of the first map pass to its base change: the second
projection of the square is flat of the same pure relative dimension. -/
@[blueprint "vector_bundle_nonnegative_cycle_trivial_bundle.localization_stratification.flat_pure_base_change"]
theorem twoCartesianSquare_snd_flat_pure
    {F G H : SchPseudofunctor.{u}} {f : F ⟶ G} {g : H ⟶ G}
    (sq : TwoCartesianSquare f g) {n : ℕ}
    (hf : IsFlatMorphismDMStacks f) (hn : IsPureRelativeDimensionDMStacks f n) :
    IsFlatMorphismDMStacks sq.snd ∧ IsPureRelativeDimensionDMStacks sq.snd n := by
  refine ⟨fun T t U p hpEt hpSurj => ?_, fun T t => ?_⟩
  · have hscheme : homOfStrongTrans (p.vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} sq.snd t)) =
        homOfStrongTrans ((p.vcomp (pastingMap sq t)).vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (t.vcomp g))) := by
      have e := (α_ p (pastingMap sq t) _) ≪≫
        Bicategory.whiskerLeftIso p
          (TauCeti.Stack.twoFiberProduct.liftCompSnd f (t.vcomp g) _ _ _)
      ext c x
      exact Pseudofunctor.ofPresheaf.eq_of_hom ((e.inv.as.app ⟨c⟩).toNatTrans.app ⟨⟨x⟩⟩)
    have hflat := hf T (t.vcomp g) U (p.vcomp (pastingMap sq t))
      (pastingMap_rep_comp sq t p hpEt) (pastingMap_rep_comp sq t p hpSurj)
    rwa [hscheme]
  · constructor
    · obtain ⟨U, p', hp'Et, hp'Surj⟩ := (hn T (t.vcomp g)).1
      let q : (schemeStack U).toSchPseudofunctor ⟶
          TauCeti.Stack.twoFiberProduct.{u + 1, u} sq.snd t := p' ≫ pastingInv sq t
      have he : IsRepresentableWith (HoldsViaSome @Etale) q :=
        pastingMap_rep_of_comp sq t p' hp'Et
      have hs : IsRepresentableWith (HoldsViaSome @Surjective) q :=
        pastingMap_rep_of_comp sq t p' hp'Surj
      exact ⟨U, q, he, hs⟩
    · intro U p hpEt hpSurj
      have hscheme : homOfStrongTrans (p.vcomp
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} sq.snd t)) =
          homOfStrongTrans ((p.vcomp (pastingMap sq t)).vcomp
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (t.vcomp g))) := by
        have e := (α_ p (pastingMap sq t) _) ≪≫
          Bicategory.whiskerLeftIso p
            (TauCeti.Stack.twoFiberProduct.liftCompSnd f (t.vcomp g) _ _ _)
        ext c x
        exact Pseudofunctor.ofPresheaf.eq_of_hom ((e.inv.as.app ⟨c⟩).toNatTrans.app ⟨⟨x⟩⟩)
      have hdim := (hn T (t.vcomp g)).2 U (p.vcomp (pastingMap sq t))
        (pastingMap_rep_comp sq t p hpEt) (pastingMap_rep_comp sq t p hpSurj)
      rwa [hscheme]

end HodgeAtoms.Stack
