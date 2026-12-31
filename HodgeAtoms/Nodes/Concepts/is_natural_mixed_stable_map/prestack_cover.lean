module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_cover_matching
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.prestack_descend
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.prestack_cancel
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_family_descent
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_iso_of_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.total_iso
import TauCeti.AlgebraicGeometry.Geometrically.Connected

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A local comparison descends when the first family is rigid on split covers. -/
theorem strongTransIso_of_prestack_scheme_cover
    {K : SchPseudofunctor.{0}} [hK : ∀ V : Scheme.{0}, IsGroupoid (K.obj ⟨op V⟩)]
    [K.IsPrestack Scheme.fppfTopology]
    {M : StackInGroupoids.{0}} {U B : Scheme.{0}}
    (b : StackInGroupoids.Hom M (schemeStack B)) (π : U ⟶ B)
    [GeometricallyConnected π] [Flat π] [LocallyOfFinitePresentation π] [Surjective π]
    (F G : M.toSchPseudofunctor ⟶ K) :
    let P := TauCeti.Stack.twoFiberProduct.{1,0} b (schemeStackMap π)
    let z := TauCeti.Stack.twoFiberProduct.fst.{1,0} b (schemeStackMap π)
    let A := map (z ≫ F)
    (∀ {x y : P.CoGrothendieck} (p : y ⟶ x),
      GeometricallyConnected p.base → Flat p.base → LocallyOfFinitePresentation p.base →
      ∀ (s : x ⟶ y), s ≫ p = 𝟙 x →
      ∀ a : A.obj y ≅ A.obj y, a.hom.base = 𝟙 _ →
        A.map s ≫ a.hom = A.map s → a.hom = 𝟙 _) →
    Nonempty (z ≫ F ≅ z ≫ G) → Nonempty (F ≅ G) := by
  intro P z A rigid e
  let L := map z
  unfold A at rigid
  rw [map_comp_eq] at rigid
  have loc : ∃ t : L ⋙ map F ≅ L ⋙ map G,
      ∀ x, (Pseudofunctor.CoGrothendieck.forget K).map (t.hom.app x) = 𝟙 x.base := by
    unfold L
    obtain ⟨i⟩ := e
    refine ⟨(mapCompIso z F).symm ≪≫ coGrothendieckMapIsoOfIso i ≪≫ mapCompIso z G,
      fun x => ?_⟩
    change (Pseudofunctor.CoGrothendieck.forget K).map
      (𝟙 _ ≫ (coGrothendieckMapIsoOfIso i).hom.app x ≫ 𝟙 _) = _
    rw [Category.id_comp, Category.comp_id]
    rw [coGrothendieckMapIsoOfIso_hom_app]
    rfl
  obtain ⟨t, ht⟩ := loc
  obtain ⟨D, p, hp, lift⟩ := scheme_cover_total_lifts b π
  have cov (x : M.toSchPseudofunctor.CoGrothendieck) : GeometricallyConnected (p x).base ∧
      Flat (p x).base ∧ LocallyOfFinitePresentation (p x).base ∧ Surjective (p x).base := by
    obtain ⟨v, ⟨i⟩⟩ := hp x
    exact ⟨(MorphismProperty.arrow_mk_iso_iff (@GeometricallyConnected) i).mpr inferInstance,
      (MorphismProperty.arrow_mk_iso_iff (@Flat) i).mpr inferInstance,
      (MorphismProperty.arrow_mk_iso_iff (@LocallyOfFinitePresentation) i).mpr inferInstance,
      (MorphismProperty.arrow_mk_iso_iff (@Surjective) i).mpr inferInstance⟩
  have hl {x y : M.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) :
      ∃ m : L.obj (D x) ⟶ L.obj (D y), m ≫ p y = p x ≫ f ∧
        (map F).map m ≫ t.hom.app (D y) = t.hom.app (D x) ≫ (map G).map m := by
    obtain ⟨m, h⟩ := lift f
    exact ⟨L.map m, h, t.hom.naturality m⟩
  have ex (x : M.toSchPseudofunctor.CoGrothendieck) :
      ∃ k : (map F).obj x ⟶ (map G).obj x, k.base = 𝟙 x.base ∧
        (map F).map (p x) ≫ k = t.hom.app (D x) ≫ (map G).map (p x) := by
    obtain ⟨hc,hf,hl,hs⟩ := cov x
    have : Flat ((map F).map (p x)).base := hf
    have : LocallyOfFinitePresentation ((map F).map (p x)).base := hl
    have : Surjective ((map F).map (p x)).base := hs
    have ht' : (t.hom.app (D x)).base = 𝟙 (D x).base := ht _
    have hb : (t.hom.app (D x) ≫ (map G).map (p x)).base = (p x).base ≫ 𝟙 x.base := by
      change (t.hom.app (D x)).base ≫ (p x).base = _
      rw [ht']
      exact (Category.id_comp (p x).base).trans (Category.comp_id _).symm
    exact total_arrow_descend_prestack K hK (y := (map G).obj x) ((map F).map (p x)) (𝟙 x.base)
      (t.hom.app (D x) ≫ (map G).map (p x)) hb
      (mixedPrincipalCoverMatching b π hK F rigid (D x) (p x) hc hf hl
        (t.hom.app (D x) ≫ (map G).map (p x)) (𝟙 x.base) hb)
  have cancel (x y : M.toSchPseudofunctor.CoGrothendieck)
      (f g : (map F).obj x ⟶ (map G).obj y) (hb : f.base = g.base)
      (he : (map F).map (p x) ≫ f = (map F).map (p x) ≫ g) : f = g := by
    have : Flat ((map F).map (p x)).base := (cov x).2.1
    have : LocallyOfFinitePresentation ((map F).map (p x)).base := (cov x).2.2.1
    have : Surjective ((map F).map (p x)).base := (cov x).2.2.2
    exact total_arrow_cancel_prestack K hK ((map F).map (p x)) hb he
  obtain ⟨tau, htau⟩ := mixedStableFamilyIsoDescent K (map F) (map G)
    (Iso.refl (Pseudofunctor.CoGrothendieck.forget M.toSchPseudofunctor))
    (fun x => L.obj (D x)) p (fun x => t.hom.app (D x)) (fun x => ht (D x)) hl ex cancel
  exact strongTransIso_of_mapIso F G tau htau

end HodgeAtoms.Stack
