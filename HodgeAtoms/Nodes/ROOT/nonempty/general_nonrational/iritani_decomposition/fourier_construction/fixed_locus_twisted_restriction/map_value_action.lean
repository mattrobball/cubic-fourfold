module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change
public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "evC(" F "," s "," hY "," hU "," hM "," e ")" =>
  (dmDerivedPullbackCompIso F s hY hU hM).symm ≪≫ dmEtaleDerivedTwoMorphism hY hM e

/-- Evaluation at a section is natural in a morphism of the two complexes on the curve, even when the maps into the target differ. -/
theorem bigJFixed_mapValueNatural {M U Y : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hY : IsDeligneMumford Y)
    (π : StackInGroupoids.Hom U M) (F G : StackInGroupoids.Hom U Y)
    (s : StackInGroupoids.Hom M U)
    (c : Cell(M, M; Pseudofunctor.StrongTrans.id M.toSchPseudofunctor, s.vcomp π))
    {t : StackInGroupoids.Hom M Y} (η : Cell(M, Y; s.vcomp F, t)) (θ : Cell(M, Y; s.vcomp G, t))
    (Z : D[Y]) (χ : (dmStackDerivedPullback G hY hU).obj Z ⟶ (dmStackDerivedPullback F hY hU).obj Z) :
    (R*(π,hM,hU)).map χ ≫ mapValue hM hU hY π F s c η Z =
      mapValue hM hU hY π G s c θ Z ≫ (evC(G,s,hY,hU,hM,θ)).inv.app Z ≫
        (dmStackDerivedPullback s hU hM).map χ ≫ (evC(F,s,hY,hU,hM,η)).hom.app Z := by
  let d := dmDerivedPullbackIdentityIso M hM
  let e := dmEtaleDerivedTwoMorphism hM hM c ≪≫ dmDerivedPullbackCompIso π s hM hU hM
  let H := dmStackDerivedPullback s hU hM
  let R := R*(π,hM,hU)
  let A := adj(π,hM,hU)
  rw [mapValue_eq, mapValue_eq, mapEvaluation_eq, mapEvaluation_eq]
  have h := A.counit.naturality χ
  change (dmStackDerivedPullback π hM hU).map (R.map χ) ≫ A.counit.app _ = A.counit.app _ ≫ χ at h
  have hn := d.inv.naturality (R.map χ)
  rw [Functor.id_map] at hn
  rw [← Category.assoc (R.map χ), hn, Category.assoc, e.hom.naturality_assoc]
  simp only [Functor.comp_map, Category.assoc, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app_assoc]
  rw [← Category.assoc (H.map _), ← H.map_comp, h, H.map_comp, Category.assoc]
  simp only [e, Iso.trans_hom, NatTrans.comp_app, Category.assoc]
  rfl

/-- For an endomorphism of a pointed curve over the identity and a coefficient action, evaluation intertwines the induced action on derived sections with that on the marked fibre. -/
theorem bigJFixed_mapValueAction {M U Y : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    (hU : IsDeligneMumford U)
    (hY : IsDeligneMumford Y) (π : StackInGroupoids.Hom U M) (F : StackInGroupoids.Hom U Y)
    (k : StackInGroupoids.Hom U U)
    (a : Cell(U, M; π.vcomp (Pseudofunctor.StrongTrans.id M.toSchPseudofunctor), k.vcomp π)) {G : StackInGroupoids.Hom U Y}
    (ε : Cell(U, Y; k.vcomp F, G))
    (s : StackInGroupoids.Hom M U)
    (c : Cell(M, M; (Pseudofunctor.StrongTrans.id M.toSchPseudofunctor), s.vcomp π))
    (κ : Cell(M, U; s.vcomp k, (Pseudofunctor.StrongTrans.id M.toSchPseudofunctor).vcomp s))
    (hπ : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c (Pseudofunctor.StrongTrans.id M.toSchPseudofunctor) ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) s π (Pseudofunctor.StrongTrans.id M.toSchPseudofunctor) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s a ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) s k π).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ π =
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (Pseudofunctor.StrongTrans.id M.toSchPseudofunctor) ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (Pseudofunctor.StrongTrans.id M.toSchPseudofunctor)).symm ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (Pseudofunctor.StrongTrans.id M.toSchPseudofunctor) c ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) (Pseudofunctor.StrongTrans.id M.toSchPseudofunctor) s π).symm)
    {t : StackInGroupoids.Hom M Y} (η : Cell(M, Y; s.vcomp F, t)) 
    (η' : Cell(M, Y; s.vcomp G, t))
    (hη : (Bicategory.associator (B := SchPseudofunctor.{0}) s k F).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ F ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) (Pseudofunctor.StrongTrans.id M.toSchPseudofunctor) s F ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (Pseudofunctor.StrongTrans.id M.toSchPseudofunctor) η ≪≫ (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) t) =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s ε ≪≫ η') (Z : D[Y])
    (χ : (dmStackDerivedPullback G hY hU).obj Z ⟶ (dmStackDerivedPullback F hY hU).obj Z) :
    ((dmDerivedPullbackIdentityIso M hM).inv.app _ ≫ mapBaseChange hM hU hU hY π F k hM a ε Z ≫
      (R*(π,hM,hU)).map χ) ≫ mapValue hM hU hY π F s c η Z =
      mapValue hM hU hY π F s c η Z ≫ (evC(G,s,hY,hU,hM,η')).inv.app Z ≫
        (dmStackDerivedPullback s hU hM).map χ ≫ (evC(F,s,hY,hU,hM,η)).hom.app Z := by
  let g := Pseudofunctor.StrongTrans.id M.toSchPseudofunctor
  let d := dmDerivedPullbackIdentityIso M hM
  let v := mapValue hM hU hY π F s c η Z
  have hb := mapValue_baseChange hM hU hM hU hY π F k a ε s c s c κ hπ η η'
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) t) hη Z
  have hu : (dmEtaleDerivedTwoMorphism hY hM (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) t)).hom.app Z =
      (dmDerivedPullbackCompIso t g hY hM hM).hom.app Z ≫ d.hom.app ((dmStackDerivedPullback t hY hM).obj Z) := by
    have h := congrArg (fun e => e.hom.app Z) (dmEtaleDerivedPullbackLeftUnit hY hM t)
    have hl : (dmEtaleDerivedTwoMorphism hY hM (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) t)).hom.app Z =
        (dmDerivedPullbackCompIso t (𝟙 M.toSchPseudofunctor) hY hM hM).hom.app Z ≫
          (dmDerivedPullbackIdentityIso M hM).hom.app ((dmStackDerivedPullback t hY hM).obj Z) := by
      simpa using h
    exact hl
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, hu, g, Iso.inv_hom_id_app_assoc] at hb
  have hn := d.inv.naturality v
  rw [Functor.id_map] at hn
  rw [Category.assoc, Category.assoc, bigJFixed_mapValueNatural, ← Category.assoc _ (mapValue _ _ _ _ G _ _ _ _),
    ← hb, Category.assoc _ (d.hom.app _), ← Category.assoc (d.inv.app _), ← hn,
    Category.assoc, Iso.inv_hom_id_app_assoc]

end HodgeAtoms.Stack
