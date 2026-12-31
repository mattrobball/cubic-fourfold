module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_conormal_homology.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_conormal_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.ringedToposCotangentSimplicialMap_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square
public import StacksFrontier.Cotangent.SheavesOfRings.SquareFunctoriality

public section
open CategoryTheory CategoryTheory.Sheaf Opposite Simplicial
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.CategoryTheory.Sheaf
namespace HodgeAtoms.Stack
universe w

local notation "P(" f ")" => cotangentSimplicialModuleOfSheafMap f

set_option backward.isDefEq.respectTransparency false in
/-- A tower formula for differentials identifies the adjuncts after direct image. -/
theorem affineObstruction_tower_adjunct
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} {A' T : Sheaf K CommRingCat.{w}}
    (s : A ⟶ B) (g : RingedToposMorphism B T)
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (t : A' ⟶ (ringedInverseImage g.geometric).obj B)
    (h : (ringedInverseImage g.geometric).map s ≫ 𝟙 _ = a ≫ t)
    (n : ℕ) (M : SheafOfModules.{w} (ringCatSheaf T)) :
    let B' := (ringedInverseImage g.geometric).obj B
    let f : RingedToposMorphism B B' := ⟨g.geometric, 𝟙 B'⟩
    let r := t ≫ g.structureMap
    let hr : (ringedInverseImage g.geometric).map s ≫ g.structureMap = a ≫ r := by
      rw [Category.comp_id] at h
      rw [h, Category.assoc]
    let R := squareRestrict.{w,w,w} K g.structureMap
    ∀ (e : moduleDirectImage g ≅ R ⋙ moduleDirectImage f)
      (_ : ∀ V (x : ((moduleDirectImage g).obj M).val.obj V), (e.hom.app M).val.app V x = x)
      (p : (P(r)).obj (op ⦋n⦌) ⟶ M) (q : (P(t)).obj (op ⦋n⦌) ⟶ R.obj M),
      (∀ (U : D) (x : ((presheafCotangentAugmentedStages t.hom).obj (op ⦋n⦌)).left.right.obj (op U)),
        (q.val.app (op U) (cotangentSheafGenerator t n U x) : M.val.obj (op U)) =
        p.val.app (op U) (cotangentSheafGenerator r n U
          ((PresheafPolynomial.stageEquiv r.hom (op U) (n+1)).symm
            (TauCeti.PolynomialResolution.map ((𝟙 A' : A' ⟶ A').hom.app (op U)).hom
              (g.structureMap.hom.app (op U)).hom (n+1)
              (PresheafPolynomial.stageEquiv t.hom (op U) (n+1) x))))) →
      (ringedToposCotangentSimplicialMap_exists s r g a hr).choose.app (op ⦋n⦌) ≫
        (moduleDirectImage g).map p ≫ e.hom.app M =
      (ringedToposCotangentSimplicialMap_exists s t f a h).choose.app (op ⦋n⦌) ≫
        (moduleDirectImage f).map q := by
  intro B' f r hr R e he p q hp
  let H := SheafOfModules.toSheaf (ringCatSheaf T) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
  let H' := SheafOfModules.toSheaf (ringCatSheaf B') ⋙ sheafCompose K (forget AddCommGrpCat.{w})
  let k := (ringedToposCotangentSimplicialMap_exists s r g a hr).choose.app (op ⦋n⦌)
  let u := (ringedToposCotangentSimplicialMap_exists s t f a h).choose.app (op ⦋n⦌)
  apply cotangentTerm_ext s n
  intro V x
  let z := cotangentSheafGenerator s n V x
  refine (he (op V) (((moduleDirectImage g).map p).val.app (op V) (k.val.app (op V) z))).trans ?_
  apply evaluateDirectImageSection_ext g.geometric (F := H.obj M) (V := V)
  intro U pt
  refine (evaluateDirectImageSection_map g.geometric (H.map p) pt (k.val.app (op V) z)).trans ?_
  refine Eq.trans ?_ (evaluateDirectImageSection_map f.geometric (H'.map q) pt
    (u.val.app (op V) z)).symm
  have hk := (ringedToposCotangentSimplicialMap_exists s r g a hr).choose_spec.1 n V U pt x
  have hu := (ringedToposCotangentSimplicialMap_exists s t f a h).choose_spec.1 n V U pt x
  refine (congrArg (fun m => p.val.app (op U) m) hk).trans ?_
  refine Eq.trans ?_ (congrArg (fun m => q.val.app (op U) m) hu).symm
  refine Eq.trans ?_ (hp U _).symm
  rw [RingEquiv.apply_symm_apply]
  have hb := cotangentPulledBackRingSections_square g.geometric (𝟙 B) g.structureMap
    (𝟙 B') g.structureMap (by rw [CategoryTheory.Functor.map_id]) pt
  have hb' : (g.structureMap.hom.app (op U)).hom.comp
      (cotangentPulledBackRingSections f.geometric f.structureMap pt) =
      cotangentPulledBackRingSections g.geometric g.structureMap pt := hb
  have ha : ((𝟙 A' : A' ⟶ A').hom.app (op U)).hom.comp
      (cotangentPulledBackRingSections f.geometric a pt) =
      cotangentPulledBackRingSections g.geometric a pt := rfl
  rw [← RingHom.comp_apply, ← TauCeti.PolynomialResolution.map_comp, hb', ha]

end HodgeAtoms.Stack
