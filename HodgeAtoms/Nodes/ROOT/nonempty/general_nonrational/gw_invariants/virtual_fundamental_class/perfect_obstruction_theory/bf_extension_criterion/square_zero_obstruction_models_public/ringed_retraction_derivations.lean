module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.Concepts.structure_sheaf_section_of_ringed_retraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivation_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.ringed_retraction_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPullback.RingTransport

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasBinaryProducts D]
  {A B : Sheaf J CommRingCat.{u + 1}} {R : Sheaf K CommRingCat.{u + 1}}

/-- The comparison of the pullback of the second relative differential sheaf along the
retraction with the relative differential sheaf of the base. -/
private noncomputable def ringedRetraction_differentialIso
    (p : RingedToposMorphism B R) (d : RingedToposMorphism R B)
    (e : RingedToposMorphism.Iso (p.comp d) (RingedToposMorphism.id B))
    (φ : A ⟶ B) (p₂ : RingedToposMorphism B R)
    (E : (modulePullback B R p).obj (sheafDifferentialPair φ).1 ≅
      (sheafDifferentialPair p₂.structureMap).1) :
    (modulePullback R B d).obj (sheafDifferentialPair p₂.structureMap).1 ≅ (sheafDifferentialPair φ).1 :=
  (modulePullback R B d).mapIso E.symm ≪≫
    (modulePullbackCompIso p d).symm.app (sheafDifferentialPair φ).1 ≪≫
    (modulePullbackTwoIso e).app (sheafDifferentialPair φ).1 ≪≫ (modulePullbackIdIso B).app (sheafDifferentialPair φ).1

omit [HasBinaryProducts D] in
/-- At a nested point the comparison sends the pulled back second differential to the value of
the differential of the base. -/
private theorem ringedRetraction_differentialIso_pointValue
    (p : RingedToposMorphism B R) (d : RingedToposMorphism R B)
    (e : RingedToposMorphism.Iso (p.comp d) (RingedToposMorphism.id B))
    (φ : A ⟶ B) (p₂ : RingedToposMorphism B R)
    (E : (modulePullback B R p).obj (sheafDifferentialPair φ).1 ≅
      (sheafDifferentialPair p₂.structureMap).1)
    (hE : ∀ (V : C) (U : D)
      (x : (p.geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
      (b : B.obj.obj (op V)),
      (E.hom.val.app (op U)).hom (modulePullbackPointValue p (sheafDifferentialPair φ).1 x
          ((sheafDifferentialPair φ).2.d b)) =
        (sheafDifferentialPair p₂.structureMap).2.d
          (cotangentPulledBackRingSections p.geometric p.structureMap x b))
    {V : C} {U : D} {X : C}
    (a : (p.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (a' : (d.geometric.L.obj
      ((presheafToSheaf K (Type (u + 1))).obj (yoneda.obj U))).obj.obj (op X))
    (b : B.obj.obj (op V)) :
    ((ringedRetraction_differentialIso p d e φ p₂ E).hom.val.app (op X)).hom
        (modulePullbackPointValue d (sheafDifferentialPair p₂.structureMap).1 a'
          ((sheafDifferentialPair p₂.structureMap).2.d (cotangentPulledBackRingSections p.geometric p.structureMap a b))) =
      (sheafDifferentialPair φ).2.d (evaluateDirectImageSection
        (F := (sheafCompose J (forget CommRingCat.{u + 1})).obj B)
        (RingedToposMorphism.id B).geometric
        ((e.toGeometricIso.alpha.hom.app
          ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).hom.app (op X)
          (show ((p.comp d).geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj
              (yoneda.obj V))).obj.obj (op X) from
            (d.geometric.L.map (((sheafificationAdjunction K (Type (u + 1))).homEquiv _ _).symm
              (yonedaEquiv.symm a))).hom.app (op X) a')) b) := by
  let Ω := (sheafDifferentialPair φ).1
  let n : ((p.comp d).geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj
      (yoneda.obj V))).obj.obj (op X) :=
    (d.geometric.L.map (((sheafificationAdjunction K (Type (u + 1))).homEquiv _ _).symm
      (yonedaEquiv.symm a))).hom.app (op X) a'
  let w := (e.toGeometricIso.alpha.hom.app
    ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).hom.app (op X) n
  let y := modulePullbackPointValue p Ω a ((sheafDifferentialPair φ).2.d b)
  let f₂ : (sheafCompose J (forget CommRingCat.{u + 1})).obj B ⟶
      (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
        sheafCompose J (forget AddCommGrpCat.{u + 1})).obj Ω :=
    Stacks.CategoryTheory.Sheaf.unaryOpHom (fun X x => (sheafDifferentialPair φ).2.d x)
      (fun g x => ((sheafDifferentialPair φ).2.d_map g x).symm)
  have h3 : (sheafDifferentialPair p₂.structureMap).2.d (cotangentPulledBackRingSections p.geometric p.structureMap a b) =
      (E.hom.val.app (op U)).hom y := (hE V U a b).symm
  have h4 : (((modulePullback R B d).map E.inv).val.app (op X)).hom
        (modulePullbackPointValue d (sheafDifferentialPair p₂.structureMap).1 a' ((E.hom.val.app (op U)).hom y)) =
      modulePullbackPointValue d ((modulePullback B R p).obj Ω) a' y := by
    refine (modulePullbackPointValue_naturality d E.inv a' _).trans ?_
    exact congrArg _ (congrArg (fun t : (modulePullback B R p).obj Ω ⟶
      (modulePullback B R p).obj Ω => (t.val.app (op U)).hom y) E.hom_inv_id)
  have h5 : (((modulePullbackCompIso p d).inv.app Ω ≫ (modulePullbackTwoIso e).hom.app Ω ≫
        (modulePullbackIdIso B).hom.app Ω).val.app (op X)).hom
        ((((modulePullback R B d).map E.inv).val.app (op X)).hom
          (modulePullbackPointValue d (sheafDifferentialPair p₂.structureMap).1 a' ((E.hom.val.app (op U)).hom y))) =
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
          sheafCompose J (forget AddCommGrpCat.{u + 1})).obj Ω)
        (RingedToposMorphism.id B).geometric w ((sheafDifferentialPair φ).2.d b) := by
    refine Eq.trans ?_ (ringedRetraction_modulePullback_pointValue p d e Ω a a' ((sheafDifferentialPair φ).2.d b))
    exact congrArg _ h4
  have h6 : evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
          sheafCompose J (forget AddCommGrpCat.{u + 1})).obj Ω)
        (RingedToposMorphism.id B).geometric w ((sheafDifferentialPair φ).2.d b) =
      f₂.hom.app (op X) (evaluateDirectImageSection
        (F := (sheafCompose J (forget CommRingCat.{u + 1})).obj B)
        (RingedToposMorphism.id B).geometric w b) :=
    evaluateDirectImageSection_map (RingedToposMorphism.id B).geometric f₂ w b
  refine (congrArg (fun t => ((ringedRetraction_differentialIso p d e φ p₂ E).hom.val.app
    (op X)).hom (modulePullbackPointValue d (sheafDifferentialPair p₂.structureMap).1 a' t)) h3).trans ?_
  exact h5.trans h6

/-- For a ringed retraction with a second projection, the relative differential of the base
extends to a derivation for the second projection which restricts to the universal derivation
on the image of the retraction section. -/
theorem ringedRetraction_exists_derivation_differential
    (p : RingedToposMorphism B R) (d : RingedToposMorphism R B)
    (e : RingedToposMorphism.Iso (p.comp d) (RingedToposMorphism.id B))
    (φ : A ⟶ B) (p₂ : RingedToposMorphism B R)
    (E : (modulePullback B R p).obj (sheafDifferentialPair φ).1 ≅
      (sheafDifferentialPair p₂.structureMap).1)
    (hE : ∀ (V : C) (U : D)
      (x : (p.geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
      (b : B.obj.obj (op V)),
      (E.hom.val.app (op U)).hom (modulePullbackPointValue p (sheafDifferentialPair φ).1 x
          ((sheafDifferentialPair φ).2.d b)) =
        (sheafDifferentialPair p₂.structureMap).2.d
          (cotangentPulledBackRingSections p.geometric p.structureMap x b))
    (r : B ⟶ (ringedInverseImage d.geometric).obj R)
    (c : B ≅ (ringedInverseImage d.geometric).obj ((ringedInverseImage p₂.geometric).obj B))
    (hr : r = c.hom ≫ (ringedInverseImage d.geometric).map p₂.structureMap) :
    ∃ Der : PresheafOfModulesOfCommRing.Derivation'
      (M := ((SheafOfModules.restrictScalars
        ((sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          d.structureMap)).obj (sheafDifferentialPair φ).1).val) r.hom,
      ∀ (X : Cᵒᵖ) (b : B.obj.obj X),
        Der.d ((structureSheafSectionOfRingedRetraction p d e).1.hom.app X b) =
          (sheafDifferentialPair φ).2.d b := by
  let Ω := (sheafDifferentialPair φ).1
  let Φ : (sheafDifferentialPair p₂.structureMap).1 ⟶ (moduleDirectImage d).obj Ω :=
    (modulePullbackDirectImageAdjunction R B d).homEquiv _ Ω
      (ringedRetraction_differentialIso p d e φ p₂ E).hom
  let DD := (sheafDifferentialPair p₂.structureMap).2.postcomp Φ.val
  obtain ⟨Der0, hDer0⟩ :=
    exists_derivation_restrictScalars_of_derivation_directImage d Ω p₂.structureMap DD
  let s := (structureSheafSectionOfRingedRetraction p d e).1
  let f₁ : (sheafCompose J (forget CommRingCat.{u + 1})).obj B ⟶
      (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
        sheafCompose J (forget AddCommGrpCat.{u + 1})).obj Ω :=
    Stacks.CategoryTheory.Sheaf.unaryOpHom (fun X x => Der0.d (s.hom.app X x))
      (fun g x => (Der0.d_map g (s.hom.app _ x)).symm.trans
        (congrArg _ (s.hom.naturality_apply g x).symm))
  let f₂ : (sheafCompose J (forget CommRingCat.{u + 1})).obj B ⟶
      (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
        sheafCompose J (forget AddCommGrpCat.{u + 1})).obj Ω :=
    Stacks.CategoryTheory.Sheaf.unaryOpHom (fun X x => (sheafDifferentialPair φ).2.d x)
      (fun g x => ((sheafDifferentialPair φ).2.d_map g x).symm)
  have hf : f₁ = f₂ := by
    refine ringedRetraction_hom_ext_nestedPoints p d e f₁ f₂ fun V U X a a' b => ?_
    let z := cotangentPulledBackRingSections p.geometric p.structureMap a b
    have h1 := (congrArg (fun t => Der0.d t)
      (ringedRetraction_ringSection_pointValue p d e a a' b)).trans (hDer0 a' z)
    have h2 : evaluateDirectImageSection d.geometric a' (DD.d z) =
        ((ringedRetraction_differentialIso p d e φ p₂ E).hom.val.app (op X)).hom
          (modulePullbackPointValue d (sheafDifferentialPair p₂.structureMap).1 a' ((sheafDifferentialPair p₂.structureMap).2.d z)) :=
      evaluateDirectImageSection_homEquiv d _ Ω _ a' _
    exact h1.trans (h2.trans
      (ringedRetraction_differentialIso_pointValue p d e φ p₂ E hE a a' b))
  subst hr
  exact ⟨{ d := fun {X} => Der0.d
           d_mul := fun a b => Der0.d_mul a b
           d_map := fun f x => Der0.d_map f x
           d_app := fun {X} y => Der0.d_app (c.hom.hom.app X y) },
    fun X b => congrArg (fun f => f.hom.app X b) hf⟩

omit [HasBinaryProducts D] in
/-- A derivation for the second projection transposes to a derivation into the direct image
along the retraction. -/
private theorem ringedRetraction_exists_derivation_directImage
    (d : RingedToposMorphism R B) (p₂ : RingedToposMorphism B R)
    (r : B ⟶ (ringedInverseImage d.geometric).obj R)
    (c : B ≅ (ringedInverseImage d.geometric).obj ((ringedInverseImage p₂.geometric).obj B))
    (hr : r = c.hom ≫ (ringedInverseImage d.geometric).map p₂.structureMap)
    (N : SheafOfModules.{u + 1} (ringCatSheaf B))
    (Der : PresheafOfModulesOfCommRing.Derivation'
      (M := ((SheafOfModules.restrictScalars
        ((sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          d.structureMap)).obj N).val) r.hom) :
    ∃ DD : PresheafOfModulesOfCommRing.Derivation'
        (((moduleDirectImage d).obj N).val) p₂.structureMap.hom,
      ∀ {V : D} {U : C}
        (q : (d.geometric.L.obj ((presheafToSheaf K (Type (u + 1))).obj
          (yoneda.obj V))).obj.obj (op U)) (z : R.obj.obj (op V)),
        evaluateDirectImageSection d.geometric q (DD.d z) =
          Der.d (cotangentPulledBackRingSections d.geometric (𝟙 _) q z) := by
  have hc : ∀ (Y : Cᵒᵖ) (y : ((ringedInverseImage d.geometric).obj
        ((ringedInverseImage p₂.geometric).obj B)).obj.obj Y),
      r.hom.app Y (c.inv.hom.app Y y) =
        ((ringedInverseImage d.geometric).map p₂.structureMap).hom.app Y y := by
    intro Y y
    have h1 : c.inv ≫ r = (ringedInverseImage d.geometric).map p₂.structureMap := by
      rw [hr, Iso.inv_hom_id_assoc]
    exact congrArg (fun f => f.hom.app Y y) h1
  exact exists_derivation_directImage_of_derivation_restrictScalars d N p₂.structureMap
    { d := fun {Y} => Der.d
      d_mul := fun a b => Der.d_mul a b
      d_map := fun f y => Der.d_map f y
      d_app := fun {Y} y => (congrArg (fun t => Der.d t) (hc Y y).symm).trans (Der.d_app _) }

omit [HasBinaryProducts D] in
/-- The module map on relative differentials obtained from a derivation for the second
projection takes each differential to the derivation of its retraction section. -/
private theorem ringedRetraction_transposedDerivation_d
    (p : RingedToposMorphism B R) (d : RingedToposMorphism R B)
    (e : RingedToposMorphism.Iso (p.comp d) (RingedToposMorphism.id B))
    (φ : A ⟶ B) (p₂ : RingedToposMorphism B R)
    (E : (modulePullback B R p).obj (sheafDifferentialPair φ).1 ≅
      (sheafDifferentialPair p₂.structureMap).1)
    (hE : ∀ (V : C) (U : D)
      (x : (p.geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
      (b : B.obj.obj (op V)),
      (E.hom.val.app (op U)).hom (modulePullbackPointValue p (sheafDifferentialPair φ).1 x
          ((sheafDifferentialPair φ).2.d b)) =
        (sheafDifferentialPair p₂.structureMap).2.d
          (cotangentPulledBackRingSections p.geometric p.structureMap x b))
    (N : SheafOfModules.{u + 1} (ringCatSheaf B))
    (r : B ⟶ (ringedInverseImage d.geometric).obj R)
    (Der : PresheafOfModulesOfCommRing.Derivation'
      (M := ((SheafOfModules.restrictScalars
        ((sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          d.structureMap)).obj N).val) r.hom)
    (DD : PresheafOfModulesOfCommRing.Derivation'
      (((moduleDirectImage d).obj N).val) p₂.structureMap.hom)
    (hDD : ∀ {V : D} {U : C}
      (q : (d.geometric.L.obj ((presheafToSheaf K (Type (u + 1))).obj
        (yoneda.obj V))).obj.obj (op U)) (z : R.obj.obj (op V)),
      evaluateDirectImageSection d.geometric q (DD.d z) =
        Der.d (cotangentPulledBackRingSections d.geometric (𝟙 _) q z))
    (g : (sheafDifferentialPair p₂.structureMap).1 ⟶ (moduleDirectImage d).obj N)
    (hg : (sheafDifferentialPair p₂.structureMap).2.postcomp g.val = DD)
    (X : Cᵒᵖ) (b : B.obj.obj X) :
    (((ringedRetraction_differentialIso p d e φ p₂ E).inv ≫
        ((modulePullbackDirectImageAdjunction R B d).homEquiv _ N).symm g).val.app X).hom
        ((sheafDifferentialPair φ).2.d b) =
      Der.d ((structureSheafSectionOfRingedRetraction p d e).1.hom.app X b) := by
  let Ω := (sheafDifferentialPair φ).1
  let ρ := ringedRetraction_differentialIso p d e φ p₂ E
  let G := ((modulePullbackDirectImageAdjunction R B d).homEquiv (sheafDifferentialPair p₂.structureMap).1 N).symm g
  let s := (structureSheafSectionOfRingedRetraction p d e).1
  let f₁ : (sheafCompose J (forget CommRingCat.{u + 1})).obj B ⟶
      (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
        sheafCompose J (forget AddCommGrpCat.{u + 1})).obj N :=
    Stacks.CategoryTheory.Sheaf.unaryOpHom
      (fun X x => ((ρ.inv ≫ G).val.app X).hom ((sheafDifferentialPair φ).2.d x))
      (fun g x => ((PresheafOfModules.naturality_apply (ρ.inv ≫ G).val g _).symm.trans
        (congrArg _ ((sheafDifferentialPair φ).2.d_map g x).symm)))
  let f₂ : (sheafCompose J (forget CommRingCat.{u + 1})).obj B ⟶
      (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
        sheafCompose J (forget AddCommGrpCat.{u + 1})).obj N :=
    Stacks.CategoryTheory.Sheaf.unaryOpHom (fun X x => Der.d (s.hom.app X x))
      (fun g x => (Der.d_map g (s.hom.app _ x)).symm.trans
        (congrArg _ (s.hom.naturality_apply g x).symm))
  have hf : f₁ = f₂ := by
    refine ringedRetraction_hom_ext_nestedPoints p d e f₁ f₂ fun V U X a a' b => ?_
    let z := cotangentPulledBackRingSections p.geometric p.structureMap a b
    let m := modulePullbackPointValue d (sheafDifferentialPair p₂.structureMap).1 a' ((sheafDifferentialPair p₂.structureMap).2.d z)
    have h1 := ringedRetraction_differentialIso_pointValue p d e φ p₂ E hE a a' b
    have h2 : (ρ.inv.val.app (op X)).hom ((ρ.hom.val.app (op X)).hom m) = m :=
      congrArg (fun t : (modulePullback R B d).obj (sheafDifferentialPair p₂.structureMap).1 ⟶
        (modulePullback R B d).obj (sheafDifferentialPair p₂.structureMap).1 => (t.val.app (op X)).hom m) ρ.hom_inv_id
    have h3 : (G.val.app (op X)).hom m = evaluateDirectImageSection d.geometric a' (DD.d z) := by
      refine (evaluateDirectImageSection_homEquiv d _ N G a' _).symm.trans ?_
      have hG : (modulePullbackDirectImageAdjunction R B d).homEquiv _ N G = g :=
        Equiv.apply_symm_apply _ _
      rw [hG, ← hg]
      rfl
    have h4 := (congrArg (fun t => Der.d t)
      (ringedRetraction_ringSection_pointValue p d e a a' b)).trans (hDD a' z).symm
    refine (congrArg (fun t => (G.val.app (op X)).hom ((ρ.inv.val.app (op X)).hom t))
      h1.symm).trans ?_
    exact (congrArg (G.val.app (op X)).hom h2).trans (h3.trans h4.symm)
  exact congrArg (fun f => f.hom.app X b) hf

/-- For a ringed retraction with a second projection, derivations for the second projection
which agree on the image of the retraction section are equal. -/
theorem ringedRetraction_derivation_eq_of_eq_on_section
    (p : RingedToposMorphism B R) (d : RingedToposMorphism R B)
    (e : RingedToposMorphism.Iso (p.comp d) (RingedToposMorphism.id B))
    (φ : A ⟶ B) (p₂ : RingedToposMorphism B R)
    (E : (modulePullback B R p).obj (sheafDifferentialPair φ).1 ≅
      (sheafDifferentialPair p₂.structureMap).1)
    (hE : ∀ (V : C) (U : D)
      (x : (p.geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
      (b : B.obj.obj (op V)),
      (E.hom.val.app (op U)).hom (modulePullbackPointValue p (sheafDifferentialPair φ).1 x
          ((sheafDifferentialPair φ).2.d b)) =
        (sheafDifferentialPair p₂.structureMap).2.d
          (cotangentPulledBackRingSections p.geometric p.structureMap x b))
    (N : SheafOfModules.{u + 1} (ringCatSheaf B))
    (r : B ⟶ (ringedInverseImage d.geometric).obj R)
    (c : B ≅ (ringedInverseImage d.geometric).obj ((ringedInverseImage p₂.geometric).obj B))
    (hr : r = c.hom ≫ (ringedInverseImage d.geometric).map p₂.structureMap)
    (D₁ D₂ : PresheafOfModulesOfCommRing.Derivation'
      (M := ((SheafOfModules.restrictScalars
        ((sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          d.structureMap)).obj N).val) r.hom)
    (h : ∀ (X : Cᵒᵖ) (b : B.obj.obj X),
      D₁.d ((structureSheafSectionOfRingedRetraction p d e).1.hom.app X b) =
        D₂.d ((structureSheafSectionOfRingedRetraction p d e).1.hom.app X b))
    (X : Cᵒᵖ) (x : ((ringedInverseImage d.geometric).obj R).obj.obj X) :
    D₁.d x = D₂.d x := by
  obtain ⟨DD₁, h₁⟩ := ringedRetraction_exists_derivation_directImage d p₂ r c hr N D₁
  obtain ⟨DD₂, h₂⟩ := ringedRetraction_exists_derivation_directImage d p₂ r c hr N D₂
  obtain ⟨g₁, hg₁⟩ :=
    (sheafDifferentialPair_universal p₂.structureMap ((moduleDirectImage d).obj N)).2 DD₁
  obtain ⟨g₂, hg₂⟩ :=
    (sheafDifferentialPair_universal p₂.structureMap ((moduleDirectImage d).obj N)).2 DD₂
  let ρ := ringedRetraction_differentialIso p d e φ p₂ E
  let G := (modulePullbackDirectImageAdjunction R B d).homEquiv (sheafDifferentialPair p₂.structureMap).1 N
  have hΘ : ρ.inv ≫ G.symm g₁ = ρ.inv ≫ G.symm g₂ := by
    apply (sheafDifferentialPair_universal φ N).1
    ext V b
    exact (ringedRetraction_transposedDerivation_d p d e φ p₂ E hE N r D₁ DD₁ h₁ g₁ hg₁ V b).trans
      ((h V b).trans
        (ringedRetraction_transposedDerivation_d p d e φ p₂ E hE N r D₂ DD₂ h₂ g₂ hg₂ V b).symm)
  have hgg : g₁ = g₂ := G.symm.injective ((cancel_epi ρ.inv).1 hΘ)
  have hDD : DD₁ = DD₂ := by rw [← hg₁, ← hg₂, hgg]
  refine eq_of_forall_pullback_data d N (U := X.unop) (s := D₁.d x) (t := D₂.d x) x ?_
  intro U' f V q z hz
  have k₁ : N.val.map f.op (D₁.d x) = evaluateDirectImageSection d.geometric q (DD₁.d z) :=
    (D₁.d_map f.op x).symm.trans ((congrArg (fun t => D₁.d t) hz.symm).trans (h₁ q z).symm)
  have k₂ : N.val.map f.op (D₂.d x) = evaluateDirectImageSection d.geometric q (DD₂.d z) :=
    (D₂.d_map f.op x).symm.trans ((congrArg (fun t => D₂.d t) hz.symm).trans (h₂ q z).symm)
  rw [k₁, k₂, hDD]

end HodgeAtoms.Stack
