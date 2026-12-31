module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_simplicial_map_of_eta
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_composition_underlying
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_differential_nat_on_classes
public noncomputable section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u w

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
/-- The map from a sheafified representable given by a section. -/
local notation "SecMap" J:max U:max F:max x:max =>
  ((sheafificationAdjunction J (Type _)).homEquiv (yoneda.obj U) F).symm (yonedaEquiv.symm x)

open CategoryTheory.Sheaf
/-- Inverse-image ring sections along a composite are evaluated successively
using the canonical comparison between the two inverse images. -/
theorem bigJFixed_tower_sections
    {C D E : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {K' : GrothendieckTopology E}
    (g : GeometricMorphism J K) (g' : GeometricMorphism K K') (k : GeometricMorphism J K')
    (e : GeometricMorphism.Iso k (g.comp g')) (A : Sheaf J CommRingCat.{w})
    {V : C} {U : D} {W : E}
    (σ : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (τ : (g'.L.obj ((presheafToSheaf K (Type w)).obj (yoneda.obj U))).obj.obj (op W)) :
    let χ := RingedToposMorphism.inverseImageTwoMorphismComparison e ≪≫
      RingedToposMorphism.inverseImageCompositionComparison g g'
    let p := (e.alpha.inv.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).hom.app (op W)
      ((g'.L.map (SecMap K U (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))) σ)).hom.app
        (op W) τ)
    cotangentPulledBackRingSections k (𝟙 ((ringedInverseImage k).obj A)) p =
      (cotangentPulledBackRingSections g' (χ.inv.app A) τ).comp
        (cotangentPulledBackRingSections g (𝟙 ((ringedInverseImage g).obj A)) σ) := by
  intro χ p
  let a := (𝟙 ((ringedInverseImage g).obj A))
  let a' := χ.inv.app A
  let b := 𝟙 ((ringedInverseImage k).obj A)
  let B := (ringedInverseImage g).obj A
  let B' := (ringedInverseImage k).obj A
  have hb : (sheafCompose K' (forget CommRingCat.{w})).map b =
      e.alpha.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj A) ≫
        g'.L.map ((sheafCompose K (forget CommRingCat.{w})).map a) ≫
          (sheafCompose K' (forget CommRingCat.{w})).map a' := by
    have h := inverseImageCompositionComparison_underlying
      (show RingedToposMorphism A B from ⟨g, 𝟙 _⟩)
      (show RingedToposMorphism B ((ringedInverseImage g').obj B) from ⟨g', 𝟙 _⟩)
    have ht : (sheafCompose K' (forget CommRingCat.{w})).map (χ.hom.app A) =
        e.alpha.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj A) := by
      dsimp only [χ, Iso.trans_hom, NatTrans.comp_app]
      rw [Functor.map_comp, h, Category.comp_id]
      rfl
    dsimp only [b, a, a']
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, ← ht,
      ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  have H : (e.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).hom.app (op W) p =
      (g'.L.map (SecMap K U (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))) σ)).hom.app
        (op W) τ := by
    exact congrArg (fun m => m.hom.app (op W)
      ((g'.L.map (SecMap K U (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))) σ)).hom.app
        (op W) τ)) (e.alpha.inv_hom_id_app _)
  apply RingHom.ext
  intro z
  let ℓ := SecMap J V ((sheafCompose J (forget CommRingCat.{w})).obj A) z
  let φ := (sheafCompose K (forget CommRingCat.{w})).map a
  let φ' := (sheafCompose K' (forget CommRingCat.{w})).map a'
  refine (pulledBackRingSections_eval k b p z).symm.trans ?_
  refine Eq.trans ?_ (pulledBackRingSections_eval g' a' τ _)
  have h₁ : SecMap K U (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))) σ ≫
      (g.L.map ℓ ≫ φ) = SecMap K U ((sheafCompose K (forget CommRingCat.{w})).obj B)
        (cotangentPulledBackRingSections g a σ z) :=
    (sheafifiedYonedaMap_comp K σ (g.L.map ℓ ≫ φ)).trans
      (congrArg (fun x => SecMap K U ((sheafCompose K (forget CommRingCat.{w})).obj B) x)
        (pulledBackRingSections_eval g a σ z))
  have h₂ : k.L.map ℓ ≫ (sheafCompose K' (forget CommRingCat.{w})).map b =
      e.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V)) ≫
        g'.L.map (g.L.map ℓ ≫ φ) ≫ φ' := by
    have hn : k.L.map ℓ ≫ e.alpha.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj A) =
        e.alpha.hom.app _ ≫ g'.L.map (g.L.map ℓ) := e.alpha.hom.naturality ℓ
    rw [hb, ← Category.assoc, hn, Functor.map_comp]
    simp only [Category.assoc]
    rfl
  refine (congrArg (fun m => m.hom.app (op W) p) h₂).trans ?_
  refine (congrArg (fun x => φ'.hom.app (op W) ((g'.L.map (g.L.map ℓ ≫ φ)).hom.app (op W) x))
    H).trans ?_
  refine congrArg (fun x => φ'.hom.app (op W) x) ?_
  exact congrArg (fun m => m.hom.app (op W) τ)
    ((g'.L.map_comp _ _).symm.trans (congrArg (fun m => g'.L.map m) h₁))

/-- Iterated evaluations detect a section of the direct image along a composite. -/
theorem bigJFixed_tower_eval_ext
    {C D E : Type (u+1)} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology E}
    (g : GeometricMorphism J K) (p : GeometricMorphism K H) (f : GeometricMorphism J H)
    (e : GeometricMorphism.Iso f (g.comp p))
    {F : Sheaf H (Type (u+1))} {V : C} (x : (g.R.obj (p.R.obj F)).obj.obj (op V))
    (y : (f.R.obj F).obj.obj (op V))
    (h : ∀ (U : D) (W : E)
      (σ : (g.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op U))
      (τ : (p.L.obj ((presheafToSheaf K (Type (u+1))).obj (yoneda.obj U))).obj.obj (op W)),
      evaluateDirectImageSection p τ (evaluateDirectImageSection (F := p.R.obj F) g σ x) =
        evaluateDirectImageSection f
          ((e.alpha.inv.app ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).hom.app (op W)
            ((p.L.map (SecMap K U (g.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))) σ)).hom.app
              (op W) τ)) y) :
    (e.beta.inv.app F).hom.app (op V) x = y := by
  have he : x = (e.beta.hom.app F).hom.app (op V) y := by
    apply evaluateDirectImageSection_ext g (F := p.R.obj F)
    intro U σ
    apply evaluateDirectImageSection_ext p (F := F)
    intro W τ
    rw [h, ← evaluateDirectImageSection_comp g p σ τ]
    rw [Sheaf.geometricIso_beta_eq_conjugate]
    exact (evaluateDirectImageSection_conjugate e.alpha.inv _ y).symm
  rw [he]
  exact congrArg (fun m => m.hom.app (op V) y) (e.beta.hom_inv_id_app F)

end HodgeAtoms.Stack
