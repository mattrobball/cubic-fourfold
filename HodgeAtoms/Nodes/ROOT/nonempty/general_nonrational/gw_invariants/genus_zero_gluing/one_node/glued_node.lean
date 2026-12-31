module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.coincidence_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_duality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_side
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_marking
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_pulled
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.coincidence_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Sheaf Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1

local notation "Mod[" X "]" => DifferentialStackModules X
local notation "SDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "deg(" X "," n ")" => singleFunctor (DifferentialStackModules X) n
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "single(" g "," hX "," hY "," n "," M ")" =>
  ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism g hX hY) n M
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "R*(" f "," hS "," hX ")" =>
  HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)

/-- The value at a composite section is the restriction to the piece followed by the value at the
section of the piece. -/
private theorem mapRestriction_comp_mapValue {Q U P : StackInGroupoids.{0}} {Y : Scheme.{0}}
    (hQ : IsDeligneMumford Q) (hU : IsDeligneMumford U) (hP : IsDeligneMumford P)
    (π : StackInGroupoids.Hom U Q) (F : StackInGroupoids.Hom U (schemeStack Y))
    (l : StackInGroupoids.Hom P U) (s : StackInGroupoids.Hom Q P)
    {ϖ : StackInGroupoids.Hom P Q} (c : Cell(P, Q; ϖ, l.vcomp π))
    {G : StackInGroupoids.Hom P (schemeStack Y)} (ε : Cell(P, schemeStack Y; l.vcomp F, G))
    (cs : Cell(Q, Q; Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor, s.vcomp ϖ))
    {u : StackInGroupoids.Hom Q (schemeStack Y)} (η : Cell(Q, schemeStack Y; s.vcomp G, u))
    (Z : DerivedCategory Mod[schemeStack Y]) :
    mapRestriction hQ hU hP (SDM Y) π F l c ε Z ≫ mapValue hQ hP (SDM Y) ϖ G s cs η Z =
      mapValue hQ hU (SDM Y) π F (s.vcomp l)
        (cs ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s c ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) s l π).symm)
        (Bicategory.associator (B := SchPseudofunctor.{0}) s l F ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s ε ≪≫ η) Z := by
  have hn1 := (dmDerivedPullbackIdentityIso Q hQ).inv.naturality
    (mapRestriction hQ hU hP (SDM Y) π F l c ε Z)
  simp only [Functor.id_map] at hn1
  have hn2 := ((dmEtaleDerivedTwoMorphism hQ hQ cs) ≪≫
    dmDerivedPullbackCompIso ϖ s hQ hP hQ).hom.naturality
    (mapRestriction hQ hU hP (SDM Y) π F l c ε Z)
  simp only [Functor.comp_obj, Functor.comp_map] at hn2
  have hφ := derivedAdj_map_homEquiv_comp_counit
    (DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism ϖ hQ hP)))
    (mapEvaluation hQ hU hP (SDM Y) π F l c ε Z)
  rw [← mapRestriction_eq] at hφ
  have hcomp := mapEvaluation_comp hQ hU hP hQ (SDM Y) π F l s c cs ε η Z
  rw [mapValue_eq, mapValue_eq, hcomp, mapEvaluation_eq]
  simp only [← Category.assoc]
  rw [hn1, Category.assoc _ _ (((dmEtaleDerivedTwoMorphism hQ hQ cs) ≪≫
      dmDerivedPullbackCompIso ϖ s hQ hP hQ).hom.app _), hn2,
    Category.assoc _ _ ((dmStackDerivedPullback s hP hQ).map _),
    Category.assoc _ ((dmStackDerivedPullback s hP hQ).map _)
      ((dmStackDerivedPullback s hP hQ).map _),
    ← Functor.map_comp]
  simp only [Category.assoc]
  exact congrArg (fun x => (dmDerivedPullbackIdentityIso Q hQ).inv.app _ ≫
    ((dmEtaleDerivedTwoMorphism hQ hQ cs) ≪≫ dmDerivedPullbackCompIso ϖ s hQ hP hQ).hom.app _ ≫
    (dmStackDerivedPullback s hP hQ).map x ≫
    ((dmDerivedPullbackCompIso G s (SDM Y) hP hQ).inv.app Z ≫
      (dmEtaleDerivedTwoMorphism (SDM Y) hQ η).hom.app Z)) hφ

/-- The marking compatibility of a section of a pulled-back piece, as a section of the pulled-back
curves. -/
private theorem pulledCurveSection_piece_marking {D C L Q : StackInGroupoids.{0}}
    {π : StackInGroupoids.Hom C D} {πL : StackInGroupoids.Hom L D}
    {q : StackInGroupoids.Hom Q D}
    (s : StackInGroupoids.Hom D L)
    (c : Cell(D, D; Pseudofunctor.StrongTrans.id D.toSchPseudofunctor, s.vcomp πL))
    (l : StackInGroupoids.Hom L C) (cl : Cell(L, D; πL, l.vcomp π)) :
    ∃ a : Cell(Q, C; ((pulledCurveSection q s c).vcomp (pulledCurvePiece q l cl)).vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q π), q.vcomp (s.vcomp l)),
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
          (pulledCurveSection_over q s c ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (pulledCurveSection q s c)
              (pulledCurvePiece_over q l cl) ≪≫
            (Bicategory.associator (B := SchPseudofunctor.{0}) (pulledCurveSection q s c)
              (pulledCurvePiece q l cl) fst(q,π)).symm) q ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) ((pulledCurveSection q s c).vcomp
            (pulledCurvePiece q l cl)) fst(q,π) q ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) ((pulledCurveSection q s c).vcomp
            (pulledCurvePiece q l cl)) (twoFibreProductComm q π) ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) ((pulledCurveSection q s c).vcomp
            (pulledCurvePiece q l cl)) (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q π) π).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a π ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) q (s.vcomp l) π =
        Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q).symm ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q
            (c ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s cl ≪≫
              (Bicategory.associator (B := SchPseudofunctor.{0}) s l π).symm) := by
  obtain ⟨aL, hm⟩ := pulledCurveSection_marking q s c
  have hfstinv : ∀ {F G H K : SchPseudofunctor.{0}} (f : F ⟶ G) (g : H ⟶ G)
      (A : K ⟶ F) (B : K ⟶ H) (θ : A ≫ f ≅ B ≫ g) (t : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (k : K.obj t), ((twoFibreProductLift_fstIso f g A B θ).inv.as.app t).toNatTrans.app k = 𝟙 _ := by
    intro F G H K f g A B θ t k
    have h := congrArg (fun m => (m.as.app t).toNatTrans.app k)
      (twoFibreProductLift_fstIso f g A B θ).hom_inv_id
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
      twoFibreProductLift_fstIso_hom_app, CategoryTheory.Category.id_comp] at h
    exact h
  have hsndinv : ∀ {F G H K : SchPseudofunctor.{0}} (f : F ⟶ G) (g : H ⟶ G)
      (A : K ⟶ F) (B : K ⟶ H) (θ : A ≫ f ≅ B ≫ g) (t : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (k : K.obj t), ((twoFibreProductLift_sndIso f g A B θ).inv.as.app t).toNatTrans.app k = 𝟙 _ := by
    intro F G H K f g A B θ t k
    have h := congrArg (fun m => (m.as.app t).toNatTrans.app k)
      (twoFibreProductLift_sndIso f g A B θ).hom_inv_id
    simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
      twoFibreProductLift_sndIso_hom_app, CategoryTheory.Category.id_comp] at h
    exact h
  refine ⟨(Bicategory.associator (B := SchPseudofunctor.{0}) (pulledCurveSection q s c) (pulledCurvePiece q l cl)
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q π)) ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (pulledCurveSection q s c)
      (twoFibreProductLift_sndIso q π _ _ _) ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) (pulledCurveSection q s c)
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πL) l).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) aL l ≪≫
    Bicategory.associator (B := SchPseudofunctor.{0}) q s l, ?_⟩
  apply Iso.ext
  ext T x
  have h2 := congrArg (fun m : Cell(Q, D; (Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor).vcomp q,
      q.vcomp (s.vcomp πL)) => ((m ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s cl ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) s l π).symm)).hom.as.app T).toNatTrans.app x) hm
  simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app, Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app,
    Pseudofunctor.StrongTrans.leftUnitor_hom_as_app,
    Pseudofunctor.StrongTrans.rightUnitor_hom_as_app, Pseudofunctor.StrongTrans.leftUnitor_inv_as_app,
    Pseudofunctor.StrongTrans.rightUnitor_inv_as_app,
    Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_app, Cat.associator_inv_app, Iso.trans_hom, Iso.symm_hom,
    CategoryTheory.Category.assoc] at h2 ⊢
  simp only [pulledCurveSection_over, pulledCurveSection, pulledCurvePiece, pulledCurvePiece_over,
    twoFibreProductComm, Pseudofunctor.StrongTrans.comp_app, CategoryTheory.Functor.comp_obj] at h2 ⊢
  simp [TauCeti.Stack.twoFiberProduct.liftCompFst, TauCeti.Stack.twoFiberProduct.liftCompSnd,
    twoFibreProductLift_fstIso_hom_app, twoFibreProductLift_sndIso_hom_app, hfstinv, hsndinv,
    TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
    TauCeti.Stack.twoFiberProduct.lift_app_toFunctor] at h2 ⊢
  try erw [CategoryTheory.Functor.map_id]
  try erw [CategoryTheory.Category.id_comp]
  try erw [CategoryTheory.Category.comp_id]
  try erw [Pseudofunctor.StrongTrans.comp_app]
  try erw [CategoryTheory.Functor.map_id]
  try erw [CategoryTheory.Category.id_comp]
  try erw [CategoryTheory.Category.comp_id]
  have hiso : (((Pseudofunctor.StrongTrans.vcomp (pulledCurveSection q s c)
        (pulledCurvePiece q l cl)).app T).toFunctor.obj x).iso.hom =
      (((pulledCurveSection q s c).app T).toFunctor.obj x).iso.hom ≫
      (cl.hom.as.app T).toNatTrans.app
        (((TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πL).app T).toFunctor.obj
          (((pulledCurveSection q s c).app T).toFunctor.obj x)) ≫ 𝟙 _ := by
    rfl
  have hnat : (cl.hom.as.app T).toNatTrans.app
        (((TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πL).app T).toFunctor.obj
          (((pulledCurveSection q s c).app T).toFunctor.obj x)) ≫
      (π.app T).toFunctor.map ((l.app T).toFunctor.map ((aL.hom.as.app T).toNatTrans.app x)) =
      (πL.app T).toFunctor.map ((aL.hom.as.app T).toNatTrans.app x) ≫
      (cl.hom.as.app T).toNatTrans.app ((s.app T).toFunctor.obj ((q.app T).toFunctor.obj x)) :=
    ((cl.hom.as.app T).toNatTrans.naturality ((aL.hom.as.app T).toNatTrans.app x)).symm
  try erw [CategoryTheory.Category.id_comp]
  try erw [CategoryTheory.Category.id_comp]
  try erw [CategoryTheory.Category.id_comp]
  try erw [CategoryTheory.Category.id_comp]
  try erw [CategoryTheory.Category.comp_id]
  try erw [CategoryTheory.Category.comp_id]
  erw [hiso]
  try erw [CategoryTheory.Category.id_comp]
  have hnat' : (cl.hom.as.app T).toNatTrans.app
        (((TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πL).app T).toFunctor.obj
          (((pulledCurveSection q s c).app T).toFunctor.obj x)) ≫
      𝟙 (((Pseudofunctor.StrongTrans.vcomp l π).app T).toFunctor.obj
        (((TauCeti.Stack.twoFiberProduct.snd.{1, 0} q πL).app T).toFunctor.obj
          (((pulledCurveSection q s c).app T).toFunctor.obj x))) ≫
      (π.app T).toFunctor.map ((l.app T).toFunctor.map ((aL.hom.as.app T).toNatTrans.app x)) =
      (πL.app T).toFunctor.map ((aL.hom.as.app T).toNatTrans.app x) ≫
      (cl.hom.as.app T).toNatTrans.app ((s.app T).toFunctor.obj ((q.app T).toFunctor.obj x)) := by
    rw [CategoryTheory.Category.id_comp]
    exact hnat
  trans ((((pulledCurveSection q s c).app T).toFunctor.obj x).iso.hom ≫
          (πL.app T).toFunctor.map ((aL.hom.as.app T).toNatTrans.app x) ≫
          (cl.hom.as.app T).toNatTrans.app ((s.app T).toFunctor.obj ((q.app T).toFunctor.obj x)))
  · rw [CategoryTheory.Category.assoc, CategoryTheory.Category.assoc]
    exact congrArg (fun y => (((pulledCurveSection q s c).app T).toFunctor.obj x).iso.hom ≫ y) hnat'
  · repeat (erw [CategoryTheory.Category.id_comp] at h2)
    repeat (erw [CategoryTheory.Category.comp_id] at h2)
    exact h2

/-- One piece: the differential of the value at a section lifts to the obstruction complex of the maps,
and on `Q` the lift is the dual of the value map. -/
private theorem exists_piece_dualLift {S Y : Scheme.{0}} {y : Y ⟶ S} [Smooth y]
    {D L W Q U U' : StackInGroupoids.{0}} {p : StackInGroupoids.Hom W D}
    {πL : StackInGroupoids.Hom L D} {π : StackInGroupoids.Hom U W} {ρ : StackInGroupoids.Hom U L}
    {e₀ : Cell(U, D; π.vcomp p, ρ.vcomp πL)} {hW : IsDeligneMumford W} {hD : IsAlgebraicStack D}
    {h : StackInGroupoids.Hom L (schemeStack S)} {F : StackInGroupoids.Hom U (schemeStack Y)}
    {P : RelativeDmCotangentPresentation p} {E : DerivedCategory Mod[W]}
    {φE : E ⟶ P.cotangentObject hW hD} (hE : IsMapObstructionArrow y p πL π ρ e₀ hW hD h F P φE)
    (hS : IsAlgebraicStack (schemeStack S)) (d : StackInGroupoids.Hom D (schemeStack S))
    (hd : Nonempty (Cell(L, schemeStack S; πL.vcomp d, h))) (hQ : IsDeligneMumford Q)
    (hU : IsDeligneMumford U) (hU' : IsDeligneMumford U') (hπ : IsProperNodalFamily π)
    {g : StackInGroupoids.Hom Q W} {k : StackInGroupoids.Hom U' U} {π' : StackInGroupoids.Hom U' Q}
    (sq : TwoCartesianSquareAt (Y := U'.toSchPseudofunctor) π g k π')
    {a : Cell(U', W; π'.vcomp g, k.vcomp π)} (ha : (cartesianSquareCell sq).symm = a)
    {s : StackInGroupoids.Hom W U}
    (c : Cell(W, W; Pseudofunctor.StrongTrans.id W.toSchPseudofunctor, s.vcomp π))
    {s' : StackInGroupoids.Hom Q U'}
    (c' : Cell(Q, Q; Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor, s'.vcomp π'))
    (κ : Cell(Q, U; s'.vcomp k, g.vcomp s))
    (hκ : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' a ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) s' k π).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ π =
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g c ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) g s π).symm)
    (r : StackInGroupoids.Hom D L)
    (b : Cell(D, D; Pseudofunctor.StrongTrans.id D.toSchPseudofunctor, r.vcomp πL))
    (a : Cell(W, L; s.vcomp ρ, p.vcomp r))
    (ha₂ : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c p ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) s π p ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s e₀ ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) s ρ πL).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a πL ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) p r πL =
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) p).symm ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p b)
    {u : StackInGroupoids.Hom Q (schemeStack Y)} (ε : Cell(Q, schemeStack Y; g.vcomp (s.vcomp F), u))
    (dt : Cell(W, schemeStack S; (s.vcomp F).vcomp (schemeStackMap y), p.vcomp d))
    (A : RelativeDmCotangentPresentation (schemeStackMap y)) {Ω : Mod[schemeStack Y]}
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf Ret[schemeStack Y]) Ω)
    (φ : (deg(schemeStack Y,0)).obj Ω ≅ A.cotangentObject (SDM Y) hS) :
    ∃ η : Cell(Q, schemeStack Y; s'.vcomp (k.vcomp F), u),
      Nonempty (DualLift hQ hS P (schemeStackMap y) d g ε dt A φ φE
        (mapValue hQ hU' (SDM Y) π' (k.vcomp F) s' c' η
          (complexDual ((deg(schemeStack Y,0)).obj Ω)))) := by
  obtain ⟨Θ, hΘ⟩ := hE.exists_dual hU hπ hS d hd A φ
  obtain ⟨i, η, hω⟩ := exists_dual_baseChange hW hQ hU hU' hπ F sq ha c c' κ hκ (Iso.refl _)
    (Iso.refl _) ε (complexDual_isBundleComplex (A := (deg(schemeStack Y,0)).obj Ω)
      ⟨Ω, hΩ, ⟨Iso.refl _⟩⟩)
  exact ⟨η, exists_dualLift hQ hS P (schemeStackMap y) d g ε dt A hΩ φ φE Θ _
    (hΘ s c r b a ha₂ (Iso.refl _) dt) i _ hω⟩

/-- One piece of the curves glued at a node. -/
private theorem exists_pulled_dualLift {S Y : Scheme.{0}} {y : Y ⟶ S} [Smooth y]
    {D L W Q : StackInGroupoids.{0}} {πL : StackInGroupoids.Hom L D}
    {hS : IsAlgebraicStack (schemeStack S)} {hD : IsAlgebraicStack D}
    {d : StackInGroupoids.Hom D (schemeStack S)} {hW : IsDeligneMumford W} {hQ : IsDeligneMumford Q}
    {p : StackInGroupoids.Hom W D} {q : StackInGroupoids.Hom Q D} {g : StackInGroupoids.Hom Q W}
    (e : Cell(Q, D; g.vcomp p, q)) (hWL : IsDeligneMumford (twoFibreProductStack p πL))
    (hQL : IsDeligneMumford (twoFibreProductStack q πL))
    (hπL : IsProperNodalFamily (U := twoFibreProductStack p πL) (M := W) fst(p,πL))
    {F : StackInGroupoids.Hom (twoFibreProductStack p πL) (schemeStack Y)}
    {P : RelativeDmCotangentPresentation p} {E : DerivedCategory Mod[W]}
    {φE : E ⟶ P.cotangentObject hW hD}
    (hE : IsFamilyObstructionArrow y p πL hW hD (πL.vcomp d) F P φE)
    (s : StackInGroupoids.Hom D L)
    (c : Cell(D, D; Pseudofunctor.StrongTrans.id D.toSchPseudofunctor, s.vcomp πL))
    {u : StackInGroupoids.Hom Q (schemeStack Y)}
    (ε : Cell(Q, schemeStack Y; g.vcomp ((pulledCurveSection p s c).vcomp F), u))
    (dt : Cell(W, schemeStack S; ((pulledCurveSection p s c).vcomp F).vcomp (schemeStackMap y),
      p.vcomp d))
    (A : RelativeDmCotangentPresentation (schemeStackMap y)) {Ω : Mod[schemeStack Y]}
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf Ret[schemeStack Y]) Ω)
    (φ : (deg(schemeStack Y,0)).obj Ω ≅ A.cotangentObject (SDM Y) hS) :
    ∃ η : Cell(Q, schemeStack Y; (pulledCurveSection q s c).vcomp
        ((pulledCurveBaseMap πL g e).vcomp F), u),
      Nonempty (DualLift hQ hS P (schemeStackMap y) d g ε dt A φ φE
        (mapValue hQ hQL (SDM Y) fst(q,πL) ((pulledCurveBaseMap πL g e).vcomp F)
          (pulledCurveSection q s c) (pulledCurveSection_over q s c) η
          (complexDual ((deg(schemeStack Y,0)).obj Ω)))) := by
  obtain ⟨sq, hsq⟩ := pulledCurveBaseMap_cartesian πL g e
  obtain ⟨κ, hκ⟩ := pulledCurveSection_baseChange g e s c
  obtain ⟨a, ha⟩ := pulledCurveSection_marking p s c
  refine exists_piece_dualLift hE hS d ⟨Iso.refl _⟩ hQ hWL hQL hπL sq (congrArg Iso.symm hsq)
    (pulledCurveSection_over p s c) (pulledCurveSection_over q s c) κ hκ s c a ?_ ε dt A hΩ φ
  exact ha

/-- The dual characterization of the arrow of the glued maps at a section pulled back from a
section of `C ⟶ D`. This is a transparent abbreviation for that ∀-statement, so that applications
unfold it at reducible transparency. -/
private abbrev dualProperty {S Y : Scheme.{0}} (y : Y ⟶ S) [Smooth y]
    (hS : IsAlgebraicStack (schemeStack S))
    {D C Q : StackInGroupoids.{0}} {π : StackInGroupoids.Hom C D} {q : StackInGroupoids.Hom Q D}
    {hD : IsAlgebraicStack D} {hQ : IsDeligneMumford Q}
    (hU : IsDeligneMumford (twoFibreProductStack q π)) (d : StackInGroupoids.Hom D (schemeStack S))
    (Ff : StackInGroupoids.Hom (twoFibreProductStack q π) (schemeStack Y))
    (P : RelativeDmCotangentPresentation q) {G : DerivedCategory Mod[Q]}
    (ψ : G ⟶ P.cotangentObject hQ hD)
    (A : RelativeDmCotangentPresentation (schemeStackMap y)) {Ω : Mod[schemeStack Y]}
    (φ : (deg(schemeStack Y,0)).obj Ω ≅ A.cotangentObject (SDM Y) hS)
    (Θ : G ≅ complexDual ((R*(fst(q,π),hQ,hU)).obj
      ((dmStackDerivedPullback Ff (SDM Y) hU).obj (complexDual ((deg(schemeStack Y,0)).obj Ω))))) : Prop :=
  ∀ (s : StackInGroupoids.Hom Q (twoFibreProductStack q π))
    (c : Cell(Q, Q; Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor, s.vcomp fst(q,π)))
    (r : StackInGroupoids.Hom D C)
    (b : Cell(D, D; Pseudofunctor.StrongTrans.id D.toSchPseudofunctor, r.vcomp π))
    (a : Cell(Q, C; s.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q π), q.vcomp r))
    (ha : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c q ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) s fst(q,π) q ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s (twoFibreProductComm q π) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) s (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q π) π).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a π ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) q r π =
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q).symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q b)
    {t : StackInGroupoids.Hom Q (schemeStack Y)} (ε : Cell(Q, schemeStack Y; s.vcomp Ff, t))
    (dt : Cell(Q, schemeStack S; t.vcomp (schemeStackMap y), q.vcomp d)),
    pullbackToDual hQ (SDM Y) t ((deg(schemeStack Y,0)).obj Ω) ≫
        complexDualMap (mapValue hQ hU (SDM Y) fst(q,π) Ff s c ε
          (complexDual ((deg(schemeStack Y,0)).obj Ω))) ≫ Θ.inv ≫ ψ =
      (dmStackDerivedPullback t (SDM Y) hQ).map φ.hom ≫
        (RelativeDmCotangentDescent (SDM Y) hQ hS hD (schemeStackMap y) q t d dt A P).val


private theorem exists_dualProperty {S Y : Scheme.{0}} (y : Y ⟶ S) [Smooth y]
    (hS : IsAlgebraicStack (schemeStack S))
    {D C Q : StackInGroupoids.{0}} {π : StackInGroupoids.Hom C D} {q : StackInGroupoids.Hom Q D}
    {hD : IsAlgebraicStack D} {hQ : IsDeligneMumford Q}
    (hU : IsDeligneMumford (twoFibreProductStack q π))
    (hπ : IsProperNodalFamily (U := twoFibreProductStack q π) (M := Q) fst(q,π))
    (d : StackInGroupoids.Hom D (schemeStack S))
    (Ff : StackInGroupoids.Hom (twoFibreProductStack q π) (schemeStack Y))
    (P : RelativeDmCotangentPresentation q) {G : DerivedCategory Mod[Q]}
    (ψ : G ⟶ P.cotangentObject hQ hD)
    (hψ : IsFamilyObstructionArrow y q π hQ hD (π.vcomp d) Ff P ψ)
    (A : RelativeDmCotangentPresentation (schemeStackMap y)) {Ω : Mod[schemeStack Y]}
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf Ret[schemeStack Y]) Ω)
    (φ : (deg(schemeStack Y,0)).obj Ω ≅ A.cotangentObject (SDM Y) hS) :
    ∃ Θ, dualProperty y hS hU d Ff P ψ A φ Θ := by
  obtain ⟨Θ, hΘ⟩ := hψ.exists_dual hU hπ hS d ⟨Iso.refl _⟩ A φ
  refine ⟨Θ, ?_⟩
  intro s c r b a ha t ε dt
  exact hΘ s c r b a ha ε dt


section GluedNodeAux
variable {S Y : Scheme.{0}} (y : Y ⟶ S) [Smooth y]
  {D C L R W Q : StackInGroupoids.{0}} {π : StackInGroupoids.Hom C D}
  {πL : StackInGroupoids.Hom L D} {πR : StackInGroupoids.Hom R D} {N : OneNodeFamily π πL πR}
  (hS : IsAlgebraicStack (schemeStack S)) {hD : IsAlgebraicStack D}
  (d : StackInGroupoids.Hom D (schemeStack S)) {hW : IsDeligneMumford W} {hQ : IsDeligneMumford Q}
  {p : StackInGroupoids.Hom W D} {q : StackInGroupoids.Hom Q D} {g : StackInGroupoids.Hom Q W}
  {e : Cell(Q, D; g.vcomp p, q)}
variable (hWL : IsDeligneMumford (twoFibreProductStack p πL))
  (hWR : IsDeligneMumford (twoFibreProductStack p πR))
  (hQL : IsDeligneMumford (twoFibreProductStack q πL))
  (hQR : IsDeligneMumford (twoFibreProductStack q πR))
  (hU : IsDeligneMumford (twoFibreProductStack q π))
variable (hπL : IsProperNodalFamily (U := twoFibreProductStack p πL) (M := W) fst(p,πL))
  (hπR : IsProperNodalFamily (U := twoFibreProductStack p πR) (M := W) fst(p,πR))
  (hπ : IsProperNodalFamily (U := twoFibreProductStack q π) (M := Q) fst(q,π))
  (F : GluedMaps N g e Y)
variable (E : RelativePerfectObstructionTheory p hW hD) {EL ER : DerivedCategory Mod[W]}
  (φL : EL ⟶ E.presentation.cotangentObject hW hD) (φR : ER ⟶ E.presentation.cotangentObject hW hD)
  (hL : IsFamilyObstructionArrow y p πL hW hD (πL.vcomp d) F.fL E.presentation φL)
  (hR : IsFamilyObstructionArrow y p πR hW hD (πR.vcomp d) F.fR E.presentation φR)
  (i : EL ⊞ ER ≅ DerivedCategory.Q.obj E.resolution)
  (hi : i.hom ≫ E.morphism = biprod.desc φL φR)
variable (P : RelativeDmCotangentPresentation q) {G : DerivedCategory Mod[Q]}
  (ψ : G ⟶ P.cotangentObject hQ hD)
  (hψ : IsFamilyObstructionArrow y q π hQ hD (π.vcomp d) F.f P ψ)
  (u : StackInGroupoids.Hom Q (schemeStack Y)) (ε₁ : Cell(Q, schemeStack Y; g.vcomp F.valueL, u))
  (ε₂ : Cell(Q, schemeStack Y; g.vcomp F.valueR, u))
  (d₁ : Cell(W, schemeStack S; F.valueL.vcomp (schemeStackMap y), p.vcomp d))
  (d₂ : Cell(W, schemeStack S; F.valueR.vcomp (schemeStackMap y), p.vcomp d))
  (A : RelativeDmCotangentPresentation (schemeStackMap y)) {Ω : Mod[schemeStack Y]}
  (hΩ : SheafOfModules.isFiniteLocallyFree
    (TauCeti.SheafOfModules.ringCatSheaf Ret[schemeStack Y]) Ω)
  (φ : (deg(schemeStack Y,0)).obj Ω ≅ A.cotangentObject (SDM Y) hS)
variable (ηL : Cell(Q, schemeStack Y; (pulledCurveSection q N.s N.sectionL).vcomp
    ((pulledCurveBaseMap πL g e).vcomp F.fL), u))
variable (ηR : Cell(Q, schemeStack Y; (pulledCurveSection q N.t N.sectionR).vcomp
    ((pulledCurveBaseMap πR g e).vcomp F.fR), u))
variable (Θ : G ≅ complexDual ((R*(fst(q,π),hQ,hU)).obj
    ((dmStackDerivedPullback F.f (SDM Y) hU).obj (complexDual ((deg(schemeStack Y,0)).obj Ω)))))
variable (εL : Cell(twoFibreProductStack q πL, schemeStack Y;
    (pulledCurveBaseMap πL g e).vcomp F.fL, (pulledCurvePiece q N.l N.overL).vcomp F.f))
variable (εR : Cell(twoFibreProductStack q πR, schemeStack Y;
    (pulledCurveBaseMap πR g e).vcomp F.fR, (pulledCurvePiece q N.r N.overR).vcomp F.f))
variable (hδ : ∃ δ, Triangle.mk
    (biprod.lift (mapRestriction hQ hU hQL (SDM Y) fst(q,π) F.f (pulledCurvePiece q N.l N.overL)
      (pulledCurvePiece_over q N.l N.overL) εL.symm (complexDual ((deg(schemeStack Y,0)).obj Ω)))
      (mapRestriction hQ hU hQR (SDM Y) fst(q,π) F.f (pulledCurvePiece q N.r N.overR)
        (pulledCurvePiece_over q N.r N.overR) εR.symm (complexDual ((deg(schemeStack Y,0)).obj Ω))))
    (biprod.desc (mapValue hQ hQL (SDM Y) fst(q,πL) ((pulledCurveBaseMap πL g e).vcomp F.fL)
        (pulledCurveSection q N.s N.sectionL) (pulledCurveSection_over q N.s N.sectionL) ηL
        (complexDual ((deg(schemeStack Y,0)).obj Ω)))
      (-(mapValue hQ hQR (SDM Y) fst(q,πR) ((pulledCurveBaseMap πR g e).vcomp F.fR)
        (pulledCurveSection q N.t N.sectionR) (pulledCurveSection_over q N.t N.sectionR) ηR
        (complexDual ((deg(schemeStack Y,0)).obj Ω))))) δ ∈ distTriang _)

include hΩ in
/-- Auxiliary step: the normalization triangle for the glued maps. -/
private theorem exists_restriction_triangle_aux :
    ∃ (εL : Cell(twoFibreProductStack q πL, schemeStack Y;
        (pulledCurveBaseMap πL g e).vcomp F.fL, (pulledCurvePiece q N.l N.overL).vcomp F.f))
      (εR : Cell(twoFibreProductStack q πR, schemeStack Y;
        (pulledCurveBaseMap πR g e).vcomp F.fR, (pulledCurvePiece q N.r N.overR).vcomp F.f))
      (δ : (dmStackDerivedPullback u (SDM Y) hQ).obj (complexDual ((deg(schemeStack Y,0)).obj Ω)) ⟶
        ((R*(fst(q,π),hQ,hU)).obj ((dmStackDerivedPullback F.f (SDM Y) hU).obj (complexDual ((deg(schemeStack Y,0)).obj Ω))))⟦(1 : ℤ)⟧),
      Triangle.mk
        (biprod.lift (mapRestriction hQ hU hQL (SDM Y) fst(q,π) F.f (pulledCurvePiece q N.l N.overL)
          (pulledCurvePiece_over q N.l N.overL) εL.symm (complexDual ((deg(schemeStack Y,0)).obj Ω)))
          (mapRestriction hQ hU hQR (SDM Y) fst(q,π) F.f (pulledCurvePiece q N.r N.overR)
            (pulledCurvePiece_over q N.r N.overR) εR.symm (complexDual ((deg(schemeStack Y,0)).obj Ω))))
        (biprod.desc (mapValue hQ hQL (SDM Y) fst(q,πL) ((pulledCurveBaseMap πL g e).vcomp F.fL)
            (pulledCurveSection q N.s N.sectionL) (pulledCurveSection_over q N.s N.sectionL) ηL
            (complexDual ((deg(schemeStack Y,0)).obj Ω)))
          (-(mapValue hQ hQR (SDM Y) fst(q,πR) ((pulledCurveBaseMap πR g e).vcomp F.fR)
            (pulledCurveSection q N.t N.sectionR) (pulledCurveSection_over q N.t N.sectionR) ηR
            (complexDual ((deg(schemeStack Y,0)).obj Ω))))) δ ∈ distTriang _ := by
  have hZ := complexDual_isBundleComplex (A := (deg(schemeStack Y,0)).obj Ω) ⟨Ω, hΩ, ⟨Iso.refl _⟩⟩
  obtain ⟨⟨ν, hν⟩, hl, hr, hz, hfun⟩ := N.pulled q hQ hU hQL hQR
  obtain ⟨εL⟩ := F.restrictL
  obtain ⟨εR⟩ := F.restrictR
  obtain ⟨δ₀, h₀⟩ := mapRestriction_triangle hU hQ hQL hQR _ _ _ _ _ _ _ _ _
    (pulledCurveSection_over q N.s N.sectionL) (pulledCurveSection_over q N.t N.sectionR) ν hν
    hl hr hz hfun F.f εL.symm εR.symm ηL ηR hZ
  exact ⟨εL, εR, δ₀, h₀⟩

include i hi εL hδ hΩ in
/-- Auxiliary step: the coincidence triangle for the glued maps, with its second lift identified. -/
private theorem exists_triangle_aux
    (lL : DualLift (hW := hW) (hD := hD) hQ hS E.presentation (schemeStackMap y) d g ε₁ d₁ A φ φL
    (mapValue hQ hQL (SDM Y) fst(q,πL) ((pulledCurveBaseMap πL g e).vcomp F.fL)
      (pulledCurveSection q N.s N.sectionL) (pulledCurveSection_over q N.s N.sectionL) ηL
      (complexDual ((deg(schemeStack Y,0)).obj Ω))))
    (lR : DualLift (hW := hW) (hD := hD) hQ hS E.presentation (schemeStackMap y) d g ε₂ d₂ A φ φR
    (mapValue hQ hQR (SDM Y) fst(q,πR) ((pulledCurveBaseMap πR g e).vcomp F.fR)
      (pulledCurveSection q N.t N.sectionR) (pulledCurveSection_over q N.t N.sectionR) ηR
      (complexDual ((deg(schemeStack Y,0)).obj Ω)))) :
    ∃ tri : CoincidenceTriangle hQ hS E G F.valueL F.valueR (schemeStackMap y) d g u ε₁ ε₂ d₁ d₂ A φ,
        single(u,(SDM Y),hQ,0,Ω) ≫ tri.ω₂ ≫ tri.j =
          pullbackToDual hQ (SDM Y) u ((deg(schemeStack Y,0)).obj Ω) ≫
            complexDualMap (mapValue hQ hQR (SDM Y) fst(q,πR) ((pulledCurveBaseMap πR g e).vcomp F.fR)
              (pulledCurveSection q N.t N.sectionR) (pulledCurveSection_over q N.t N.sectionR) ηR
              (complexDual ((deg(schemeStack Y,0)).obj Ω))) ≫
            complexDualMap (mapRestriction hQ hU hQR (SDM Y) fst(q,π) F.f (pulledCurvePiece q N.r N.overR) (pulledCurvePiece_over q N.r N.overR) εR.symm (complexDual ((deg(schemeStack Y,0)).obj Ω))) ≫ Θ.inv := by
  obtain ⟨δ₀, h₀⟩ := hδ
  obtain ⟨T, hT⟩ := coincidenceTriangle_of_dual_inr hQ hS E i hi (schemeStackMap y) d g u ε₁ ε₂ d₁ d₂ A hΩ φ
    lL lR Θ
    (mapRestriction hQ hU hQL (SDM Y) fst(q,π) F.f (pulledCurvePiece q N.l N.overL)
      (pulledCurvePiece_over q N.l N.overL) εL.symm (complexDual ((deg(schemeStack Y,0)).obj Ω)))
    (mapRestriction hQ hU hQR (SDM Y) fst(q,π) F.f (pulledCurvePiece q N.r N.overR)
      (pulledCurvePiece_over q N.r N.overR) εR.symm (complexDual ((deg(schemeStack Y,0)).obj Ω)))
    ⟨δ₀, h₀⟩
  exact ⟨T, hT⟩

variable (hΘdual : ∀ (s : StackInGroupoids.Hom Q (twoFibreProductStack q π))
    (c : Cell(Q, Q; Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor, s.vcomp fst(q,π)))
    (r : StackInGroupoids.Hom D C)
    (b : Cell(D, D; Pseudofunctor.StrongTrans.id D.toSchPseudofunctor, r.vcomp π))
    (a : Cell(Q, C; s.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q π), q.vcomp r))
    (ha : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c q ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) s fst(q,π) q ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s (twoFibreProductComm q π) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) s (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q π) π).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a π ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) q r π =
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q).symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q b)
    {t : StackInGroupoids.Hom Q (schemeStack Y)} (ε : Cell(Q, schemeStack Y; s.vcomp F.f, t))
    (dt : Cell(Q, schemeStack S; t.vcomp (schemeStackMap y), q.vcomp d)),
    pullbackToDual hQ (SDM Y) t ((deg(schemeStack Y,0)).obj Ω) ≫
        complexDualMap (mapValue hQ hU (SDM Y) fst(q,π) F.f s c ε
          (complexDual ((deg(schemeStack Y,0)).obj Ω))) ≫ Θ.inv ≫ ψ =
      (dmStackDerivedPullback t (SDM Y) hQ).map φ.hom ≫
        (RelativeDmCotangentDescent (SDM Y) hQ hS hD (schemeStackMap y) q t d dt A P).val)
variable (T : CoincidenceTriangle hQ hS E G F.valueL F.valueR (schemeStackMap y) d g u ε₁ ε₂ d₁ d₂ A φ)
variable (hT : single(u,(SDM Y),hQ,0,Ω) ≫ T.ω₂ ≫ T.j =
    pullbackToDual hQ (SDM Y) u ((deg(schemeStack Y,0)).obj Ω) ≫
      complexDualMap (mapValue hQ hQR (SDM Y) fst(q,πR) ((pulledCurveBaseMap πR g e).vcomp F.fR)
        (pulledCurveSection q N.t N.sectionR) (pulledCurveSection_over q N.t N.sectionR) ηR
        (complexDual ((deg(schemeStack Y,0)).obj Ω))) ≫
      complexDualMap (mapRestriction hQ hU hQR (SDM Y) fst(q,π) F.f (pulledCurvePiece q N.r N.overR)
        (pulledCurvePiece_over q N.r N.overR) εR.symm (complexDual ((deg(schemeStack Y,0)).obj Ω))) ≫ Θ.inv)

include hU hQR εR ηR hΘdual hT in
/-- Auxiliary step: the coincidence triangle for the glued maps, with its second lift identified. -/
private theorem exists_compat_aux :
    ∀ dQ : Cell(Q, schemeStack S; u.vcomp (schemeStackMap y), q.vcomp d),
      single(u,(SDM Y),hQ,0,Ω) ≫ (T.ω₂ ≫ T.j) ≫ ψ =
        (dmStackDerivedPullback u (SDM Y) hQ).map φ.hom ≫
          (RelativeDmCotangentDescent (SDM Y) hQ hS hD (schemeStackMap y) q u d dQ A P).val := by
  intro dQ
  have hB := mapRestriction_comp_mapValue hQ hU hQR fst(q,π) F.f (pulledCurvePiece q N.r N.overR)
    (pulledCurveSection q N.t N.sectionR) (pulledCurvePiece_over q N.r N.overR) εR.symm
    (pulledCurveSection_over q N.t N.sectionR) ηR (complexDual ((deg(schemeStack Y,0)).obj Ω))
  obtain ⟨acell, ha⟩ := pulledCurveSection_piece_marking N.t N.sectionR N.r N.overR
  have h := hΘdual _ _ _ _ acell ha
    (Bicategory.associator (B := SchPseudofunctor.{0}) (pulledCurveSection q N.t N.sectionR)
        (pulledCurvePiece q N.r N.overR) F.f ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (pulledCurveSection q N.t N.sectionR) εR.symm ≪≫ ηR) dQ
  have step1 := congrArg (· ≫ ψ) hT
  simp only [Category.assoc] at step1
  rw [← Category.assoc (complexDualMap _) (complexDualMap _) (Θ.inv ≫ ψ), ← complexDualMap_comp] at step1
  have step2 := congrArg (fun x => pullbackToDual hQ (SDM Y) u ((deg(schemeStack Y,0)).obj Ω) ≫ complexDualMap x ≫ Θ.inv ≫ ψ) hB
  try simp only [Category.assoc] at step2
  try simp only [Category.assoc] at h
  simp only [Category.assoc] at ⊢
  exact step1.trans (step2.trans h)

end GluedNodeAux


/-- **The obstruction complex of maps from a glued curve, with the value at the node.** In the situation of
`coincidenceTriangle_of_glued` the triangle can be chosen so that its second lift into the complex `G` of the
glued maps, followed by the arrow of `G`, is the differential of the value `u` at the node. -/
theorem exists_coincidenceTriangle_node {S Y : Scheme.{0}} (y : Y ⟶ S) [Smooth y]
    {D C L R W Q : StackInGroupoids.{0}} {π : StackInGroupoids.Hom C D}
    {πL : StackInGroupoids.Hom L D} {πR : StackInGroupoids.Hom R D} {N : OneNodeFamily π πL πR}
    (hS : IsAlgebraicStack (schemeStack S)) {hD : IsAlgebraicStack D}
    (d : StackInGroupoids.Hom D (schemeStack S)) {hW : IsDeligneMumford W} {hQ : IsDeligneMumford Q}
    {p : StackInGroupoids.Hom W D} {q : StackInGroupoids.Hom Q D} {g : StackInGroupoids.Hom Q W}
    {e : Cell(Q, D; g.vcomp p, q)} (hWL : IsDeligneMumford (twoFibreProductStack p πL))
    (hWR : IsDeligneMumford (twoFibreProductStack p πR))
    (hQL : IsDeligneMumford (twoFibreProductStack q πL))
    (hQR : IsDeligneMumford (twoFibreProductStack q πR))
    (hU : IsDeligneMumford (twoFibreProductStack q π))
    (hπL : IsProperNodalFamily (U := twoFibreProductStack p πL) (M := W) fst(p,πL))
    (hπR : IsProperNodalFamily (U := twoFibreProductStack p πR) (M := W) fst(p,πR))
    (hπ : IsProperNodalFamily (U := twoFibreProductStack q π) (M := Q) fst(q,π))
    (F : GluedMaps N g e Y)
    (E : RelativePerfectObstructionTheory p hW hD) {EL ER : DerivedCategory Mod[W]}
    (φL : EL ⟶ E.presentation.cotangentObject hW hD) (φR : ER ⟶ E.presentation.cotangentObject hW hD)
    (hL : IsFamilyObstructionArrow y p πL hW hD (πL.vcomp d) F.fL E.presentation φL)
    (hR : IsFamilyObstructionArrow y p πR hW hD (πR.vcomp d) F.fR E.presentation φR)
    (i : EL ⊞ ER ≅ DerivedCategory.Q.obj E.resolution)
    (hi : i.hom ≫ E.morphism = biprod.desc φL φR)
    (P : RelativeDmCotangentPresentation q) {G : DerivedCategory Mod[Q]}
    (ψ : G ⟶ P.cotangentObject hQ hD)
    (hψ : IsFamilyObstructionArrow y q π hQ hD (π.vcomp d) F.f P ψ)
    (u : StackInGroupoids.Hom Q (schemeStack Y)) (ε₁ : Cell(Q, schemeStack Y; g.vcomp F.valueL, u))
    (ε₂ : Cell(Q, schemeStack Y; g.vcomp F.valueR, u))
    (d₁ : Cell(W, schemeStack S; F.valueL.vcomp (schemeStackMap y), p.vcomp d))
    (d₂ : Cell(W, schemeStack S; F.valueR.vcomp (schemeStackMap y), p.vcomp d))
    (A : RelativeDmCotangentPresentation (schemeStackMap y)) {Ω : Mod[schemeStack Y]}
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf Ret[schemeStack Y]) Ω)
    (φ : (deg(schemeStack Y,0)).obj Ω ≅ A.cotangentObject (SDM Y) hS) :
    ∃ tri : CoincidenceTriangle hQ hS E G F.valueL F.valueR (schemeStackMap y) d g u ε₁ ε₂ d₁ d₂ A φ,
      ∀ dQ : Cell(Q, schemeStack S; u.vcomp (schemeStackMap y), q.vcomp d),
        single(u,(SDM Y),hQ,0,Ω) ≫ (tri.ω₂ ≫ tri.j) ≫ ψ =
          (dmStackDerivedPullback u (SDM Y) hQ).map φ.hom ≫
            (RelativeDmCotangentDescent (SDM Y) hQ hS hD (schemeStackMap y) q u d dQ A P).val := by
  obtain ⟨ηL, ⟨lL⟩⟩ := exists_pulled_dualLift (hQ := hQ) e hWL hQL hπL hL N.s N.sectionL ε₁ d₁ A hΩ φ
  obtain ⟨ηR, ⟨lR⟩⟩ := exists_pulled_dualLift (hQ := hQ) e hWR hQR hπR hR N.t N.sectionR ε₂ d₂ A hΩ φ
  obtain ⟨Θ, hΘdual⟩ := exists_dualProperty (hQ := hQ) y hS hU hπ d F.f P ψ hψ A hΩ φ
  obtain ⟨εL, εR, hδ⟩ := exists_restriction_triangle_aux (hQ := hQ) hQL hQR hU F u hΩ ηL ηR
  obtain ⟨T, hT⟩ := exists_triangle_aux (hQ := hQ) y hS d hQL hQR hU F E φL φR i hi u ε₁ ε₂ d₁ d₂ A hΩ φ ηL ηR Θ εL εR hδ lL lR
  refine ⟨T, fun dQ => exists_compat_aux y hS d hQR hU F E P ψ u ε₁ ε₂ d₁ d₂ A φ ηR Θ εR hΘdual T hT dQ⟩

/-- For a family obstruction arrow, the value of the map at an attaching
section differentiates through restriction to its arm followed by evaluation. -/
theorem bigJFixed_armEvaluation {Y S : Scheme.{0}} {y : Y ⟶ S} [Smooth y]
    {M U B C : StackInGroupoids.{0}} {p : StackInGroupoids.Hom M B}
    {q : StackInGroupoids.Hom C B} {π : StackInGroupoids.Hom U M} {ρ : StackInGroupoids.Hom U C}
    {e : Cell(U, B; π.vcomp p, ρ.vcomp q)} {hM : IsDeligneMumford M} {hB : IsAlgebraicStack B}
    {h : StackInGroupoids.Hom C (schemeStack S)} {F : StackInGroupoids.Hom U (schemeStack Y)}
    {P : RelativeDmCotangentPresentation p} {E : DerivedCategory Mod[M]} {φ : E ⟶ P.cotangentObject hM hB}
    (hφ : IsMapObstructionArrow y p q π ρ e hM hB h F P φ) (hU : IsDeligneMumford U)
    (hπ : IsProperNodalFamily π) (hS : IsAlgebraicStack (schemeStack S))
    (d : StackInGroupoids.Hom B (schemeStack S)) (hd : Nonempty (Cell(C, schemeStack S; q.vcomp d, h)))
    (A : RelativeDmCotangentPresentation (schemeStackMap y))
    {Ω : DifferentialStackModules (schemeStack Y)}
    (φY : (DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack Y)) 0).obj Ω ≅
      A.cotangentObject (SDM Y) hS) :
    let K := (DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack Y)) 0).obj Ω
    ∃ Θ : E ≅ complexDual ((R*(π,hM,hU)).obj
        ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K))),
      ∀ {R : StackInGroupoids.{0}} (hR : IsDeligneMumford R)
        (l : StackInGroupoids.Hom R U) (s : StackInGroupoids.Hom M R)
        {ϖ : StackInGroupoids.Hom R M} (cl : Cell(R, M; ϖ, l.vcomp π))
        {G : StackInGroupoids.Hom R (schemeStack Y)} (ε : Cell(R, schemeStack Y; l.vcomp F, G))
        (cs : Cell(M, M; Pseudofunctor.StrongTrans.id M.toSchPseudofunctor, s.vcomp ϖ))
        (r : StackInGroupoids.Hom B C)
        (b : Cell(B, B; Pseudofunctor.StrongTrans.id B.toSchPseudofunctor, r.vcomp q))
        (a : Cell(M, C; (s.vcomp l).vcomp ρ, p.vcomp r))
        (ha : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (cs ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s cl ≪≫
            (Bicategory.associator (B := SchPseudofunctor.{0}) s l π).symm) p ≪≫
          Bicategory.associator (B := SchPseudofunctor.{0}) (s.vcomp l) π p ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (s.vcomp l) e ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{0}) (s.vcomp l) ρ q).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a q ≪≫
          Bicategory.associator (B := SchPseudofunctor.{0}) p r q =
          Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p ≪≫
          (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) p).symm ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p b)
        {t : StackInGroupoids.Hom M (schemeStack Y)} (η : Cell(M, schemeStack Y; s.vcomp G, t))
        (dt : Cell(M, schemeStack S; t.vcomp (schemeStackMap y), p.vcomp d)),
        pullbackToDual hM (SDM Y) t K ≫
            complexDualMap (mapRestriction hM hU hR (SDM Y) π F l cl ε (complexDual K) ≫
              mapValue hM hR (SDM Y) ϖ G s cs η (complexDual K)) ≫ Θ.inv ≫ φ =
          (dmStackDerivedPullback t (SDM Y) hM).map φY.hom ≫
            (RelativeDmCotangentDescent (SDM Y) hM hS hB (schemeStackMap y) p t d dt A P).val := by
  intro K
  obtain ⟨Θ, hΘ⟩ := hφ.exists_dual hU hπ hS d hd A φY
  refine ⟨Θ, ?_⟩
  intro R hR l s ϖ cl G ε cs r b a ha t η dt
  rw [mapRestriction_comp_mapValue]
  exact hΘ _ _ _ _ a ha _ dt

set_option backward.isDefEq.respectTransparency true in
set_option cleanup.letToHave false in
/-- On the pulled family the right branch at the node computes the
ambient evaluation differential. The composite includes the identity
on the ground stack as required by descent along the fixed inclusion. -/
theorem bigJFixed_binary_ambient {S Y : Scheme.{0}} (y : Y ⟶ S) [Smooth y]
    (hS : IsAlgebraicStack (schemeStack S))
    {D C V Q : StackInGroupoids.{0}} {π : StackInGroupoids.Hom C D} {q : StackInGroupoids.Hom Q D}
    {πR : StackInGroupoids.Hom V D} {hD : IsAlgebraicStack D} {hQ : IsDeligneMumford Q}
    (hU : IsDeligneMumford (twoFibreProductStack q π))
    (hV : IsDeligneMumford (twoFibreProductStack q πR))
    (hπ : IsProperNodalFamily (U := twoFibreProductStack q π) (M := Q) fst(q,π))
    (d : StackInGroupoids.Hom D (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack q π) (schemeStack Y))
    (P : RelativeDmCotangentPresentation q) {G : DerivedCategory Mod[Q]}
    (ψ : G ⟶ P.cotangentObject hQ hD)
    (hψ : IsFamilyObstructionArrow y q π hQ hD (π.vcomp d) F P ψ)
    (A : RelativeDmCotangentPresentation (schemeStackMap y)) {Ω : Mod[schemeStack Y]}
    (φ : (deg(schemeStack Y,0)).obj Ω ≅ A.cotangentObject (SDM Y) hS)
    (s : StackInGroupoids.Hom D V)
    (cs : Cell(D,D; Pseudofunctor.StrongTrans.id D.toSchPseudofunctor, s.vcomp πR))
    (l : StackInGroupoids.Hom V C) (cl : Cell(V,D; πR, l.vcomp π))
    {FR : StackInGroupoids.Hom (twoFibreProductStack q πR) (schemeStack Y)}
    {t : StackInGroupoids.Hom Q (schemeStack Y)}
    (ε : Cell(twoFibreProductStack q πR, schemeStack Y; (pulledCurvePiece q l cl).vcomp F, FR))
    (η : Cell(Q, schemeStack Y; (pulledCurveSection q s cs).vcomp FR, t)) :
    let π₀ : StackInGroupoids.Hom (twoFibreProductStack q π) Q := fst(q,π)
    let π₁ : StackInGroupoids.Hom (twoFibreProductStack q πR) Q := fst(q,πR)
    let K := (deg(schemeStack Y,0)).obj Ω
    ∃ Θ : G ≅ complexDual ((R*(π₀,hQ,hU)).obj
        ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K))),
      ∀ c : Cell(Q, schemeStack S; t.vcomp (schemeStackMap y),
        q.vcomp (d.vcomp (𝟙 (schemeStack S).toSchPseudofunctor))),
        pullbackToDual hQ (SDM Y) t K ≫
          complexDualMap (M := Q)
            (mapRestriction (ϖ := π₁) (G := FR) hQ hU hV (SDM Y) π₀ F
              (pulledCurvePiece q l cl) (pulledCurvePiece_over q l cl) ε (complexDual K) ≫
            mapValue hQ hV (SDM Y) π₁ FR (pulledCurveSection q s cs)
              (pulledCurveSection_over q s cs) η (complexDual K)) ≫ Θ.inv ≫ ψ =
          (dmStackDerivedPullback t (SDM Y) hQ).map φ.hom ≫
            (RelativeDmCotangentDescent (SDM Y) hQ hS hD (schemeStackMap y) q t
              (d.vcomp (𝟙 (schemeStack S).toSchPseudofunctor)) c A P).val := by
  intro π₀ π₁ K
  obtain ⟨Θ,hΘ⟩ := bigJFixed_armEvaluation (p := q) (q := π) (π := fst(q,π))
    (ρ := TauCeti.Stack.twoFiberProduct.snd.{1,0} q π) (e := twoFibreProductComm q π) (F := F)
    (P := P) (φ := ψ) hψ hU hπ hS
    (d.vcomp (𝟙 (schemeStack S).toSchPseudofunctor))
    ⟨Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) π
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) d)⟩ A φ
  obtain ⟨a,ha⟩ := pulledCurveSection_piece_marking (q := q) s cs l cl
  refine ⟨Θ,?_⟩
  intro c
  exact hΘ hV (pulledCurvePiece q l cl) (pulledCurveSection q s cs)
    (pulledCurvePiece_over q l cl) ε (pulledCurveSection_over q s cs) _ _ a ha η c

end HodgeAtoms.Stack
