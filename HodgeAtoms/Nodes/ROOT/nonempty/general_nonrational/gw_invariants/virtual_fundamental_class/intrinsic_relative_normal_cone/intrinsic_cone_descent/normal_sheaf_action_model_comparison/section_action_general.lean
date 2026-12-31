module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.domain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.section_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.section_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.zero_clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.section_mul

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_unit_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.module_presentation


public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

open Pseudofunctor.CoGrothendieck (map forget)
open HodgeAtoms.Cones
set_option quotPrecheck false in
set_option hygiene false in
local notation "pt(" z ", " s ")" =>
  (⟨(z).base, (scalarSectionOnTest π p (z).base s).obj (z).fiber⟩ :
    (actionDomain X N π p).CoGrothendieck)


set_option quotPrecheck false in
local notation "R(" B ")" => (commRingSheafUniverseLift.{1,0,0,1} (Scheme.bigStructureSheaf B)).obj

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Section coordinates, strict projection and the prescribed action and zero components transfer all three global scalar laws to the intrinsic comparison. -/
theorem normalSectionActionLaws {Base : Scheme.{0}}
    {X N : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X (schemeStack Base)}
    {π : StackInGroupoids.Hom N X}
    (act : HodgeAtoms.Cones.PointedContractingA1Action X N π p)
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (m : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack (X := Fbig) P).CoGrothendieck)
    {E : X.toSchPseudofunctor.CoGrothendieck ⥤ Fbig.CoGrothendieck}
    (C : IntrinsicConeActionComparisonMaps act L E m) :
    let D := C.domain.functor
    let Q := map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
      (scalarProdSnd (R(Base)) Fbig) (totalStackProj P))
      let n := m.functor ⋙ totalStackComparison P
      ∀ (s : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) →
          (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj.obj
            (op (n.obj z).base.base))
        (c : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
          let y := n.obj z
          n.obj ⟨z.base, (act.m z.base r).obj z.fiber⟩ ≅
            ⟨y.base, (L.scalar y.base (s z r)).obj y.fiber⟩)
        (z0 : ∀ z : N.toSchPseudofunctor.CoGrothendieck,
          let y := n.obj z
          n.obj ⟨z.base, (act.zeroSection.app ⟨op z.base⟩).toFunctor.obj
            ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅
            ⟨y.base, @MonoidalCategoryStruct.tensorUnit (P.obj ⟨op y.base⟩) _
              (L.monoidal y.base).toMonoidalCategoryStruct⟩),
        (∀ z r, HEq (s z r).down r) →
        (∀ z r, HEq (D.obj pt(z,r)).fiber.fst.1.as.down (s z r).down) →
        (∀ z r, ∃ e : Q.obj (D.obj pt(z,r)) = m.functor.obj z,
          C.actedOn.inv.app pt(z,r) = eqToHom e) →
        (∀ z r, HEq ((totalStackComparison P).map (C.action.hom.app pt(z,r))) (c z r).hom) →
        (∀ z, HEq (z0 z).hom ((totalStackComparison P).map
          (C.zero.hom.app ((map π).obj z) ≫
            (map (scalarZeroSection L)).map (C.projection.hom.app z)))) →
        normalGlobalScalarCoherence act L n s c z0 →
        normalGlobalScalarUnitMulCoherence act L n s c →
        intrinsicConeScalarUnitZeroComparison C ∧ intrinsicConeScalarMulComparison C := by
  intro D Q n s c z0 hs hsc hp hj hz hc hu
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact normalActionUnitClause act L m C s c hsc hp hj hu
  · exact normalActionZeroClause act L m C s c z0 hsc hp hj hz hc
  · exact normalActionMultiplication act L m C s c hs hsc hp hj hu

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A coordinate-preserving domain equivalence with strict second projection extends the section isomorphism to intrinsic comparison maps with the given zero and action components. -/
theorem normalSectionComparisonOfDomain {Base : Scheme.{0}}
    {X N : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X (schemeStack Base)}
    {π : StackInGroupoids.Hom N X}
    (act : HodgeAtoms.Cones.PointedContractingA1Action X N π p)
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ Fbig.CoGrothendieck) [E.IsEquivalence]
    (hE : E ⋙ Pseudofunctor.CoGrothendieck.forget Fbig ⋙ Over.forget Base =
      Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
    (m : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack (X := Fbig) P).CoGrothendieck)
    (h : m.functor ⋙ map (totalStackProj P) = map π ⋙ E)
    (D : (actionDomain X N π p).CoGrothendieck ≌
      (TauCeti.Stack.twoFiberProduct.{2,1,0,1}
        (scalarProdSnd (R(Base)) Fbig) (totalStackProj P)).CoGrothendieck)
    (hd : D.functor ⋙ map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
      (scalarProdSnd (R(Base)) Fbig) (totalStackProj P)) =
      map (TauCeti.Stack.twoFiberProduct.snd.{1,0} (TauCeti.Stack.twoFiberProduct.snd.{1,0}
        (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p) π) ⋙ m.functor)
    (ht : D.functor ⋙ forget (TauCeti.Stack.twoFiberProduct.{2,1,0,1}
        (scalarProdSnd (R(Base)) Fbig) (totalStackProj P)) ⋙ Over.forget Base =
        forget (actionDomain X N π p))
    (hcoord : ∀ a, let he : (D.functor.obj a).base.left = a.base := congrArg (fun G => G.obj a) ht
                   he ▸ (D.functor.obj a).fiber.fst.1.as.down =
                     a.fiber.fst.fst.down.as.appTop (AffineSpace.coord Base PUnit.unit)) :
      let n := m.functor ⋙ totalStackComparison P
      ∀ (s : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) →
          (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj.obj
            (op (n.obj z).base.base))
        (c : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
          let y := n.obj z
          n.obj ⟨z.base, (act.m z.base r).obj z.fiber⟩ ≅
            ⟨y.base, (L.scalar y.base (s z r)).obj y.fiber⟩)
        (z0 : ∀ z : N.toSchPseudofunctor.CoGrothendieck,
          let y := n.obj z
          n.obj ⟨z.base, (act.zeroSection.app ⟨op z.base⟩).toFunctor.obj
            ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅
            ⟨y.base, @MonoidalCategoryStruct.tensorUnit (P.obj ⟨op y.base⟩) _
              (L.monoidal y.base).toMonoidalCategoryStruct⟩)
        (zero : map act.zeroSection ⋙ m.functor ≅ E ⋙ map (scalarZeroSection L)),
        (∀ z r, HEq (s z r).down r) →
        (∀ z, HEq (z0 z).hom ((totalStackComparison P).map
          (zero.hom.app ((map π).obj z) ≫
            (map (scalarZeroSection L)).map ((eqToIso h.symm).hom.app z)))) →
        normalGlobalScalarCoherence act L n s c z0 →
        ∃ C : IntrinsicConeActionComparisonMaps act L E m,
          let D := C.domain.functor
          let Q := map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
            (scalarProdSnd (R(Base)) Fbig) (totalStackProj P))
        (∀ z r, HEq (D.obj pt(z,r)).fiber.fst.1.as.down (s z r).down) ∧
        (∀ z r, ∃ e : Q.obj (D.obj pt(z,r)) = m.functor.obj z,
          C.actedOn.inv.app pt(z,r) = eqToHom e) ∧
        (∀ z r, HEq ((totalStackComparison P).map (C.action.hom.app pt(z,r))) (c z r).hom) ∧
        (∀ z, HEq (z0 z).hom ((totalStackComparison P).map
          (C.zero.hom.app ((map π).obj z) ≫
            (map (scalarZeroSection L)).map (C.projection.hom.app z)))) := by
  intro n s c z0 zero hs hz hc
  obtain ⟨S,hS,hT,hC⟩ := scalarLine_equivalence_over p Fbig E hE
  obtain ⟨pr⟩ := scalarProjection_of_coordinates π p (totalStackProj P) E m.functor hE h
    S.functor D.functor hS hd (Functor.congr_obj hT) (Functor.congr_obj ht) hC hcoord
  have hval : ∀ a, HEq (D.functor.obj a).fiber.fst.1.as.down
      (a.fiber.fst.fst.down.as.appTop (AffineSpace.coord Base PUnit.unit)) := by
    intro a
    have aux {V W : Scheme.{0}} (e : V = W) (v : Γ(V, ⊤)) (w : Γ(W, ⊤)) (he : e ▸ v = w) :
        HEq v w := by subst W; exact heq_of_eq he
    exact aux (Functor.congr_obj ht a) _ _ (hcoord a)
  obtain ⟨j,hj⟩ := normalActionSectionIso act L m D.functor hd hval s c z0 hs hc
  have hsc (z : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)) :
      HEq (D.functor.obj pt(z,r)).fiber.fst.1.as.down (s z r).down := by
    have he : (pt(z,r)).fiber.fst.fst.down.as.appTop (AffineSpace.coord Base PUnit.unit) = r :=
      AffineSpace.homOfVector_appTop_coord _ _ _
    exact (hval pt(z,r)).trans ((heq_of_eq he).trans (hs z r).symm)
  have hp (z : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)) :
      ∃ e : (map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
        (scalarProdSnd (commRingSheafUniverseLift.{1,0,0,1} (Scheme.bigStructureSheaf Base)).obj Fbig)
          (totalStackProj P))).obj (D.functor.obj pt(z,r)) = m.functor.obj z,
        (eqToIso hd.symm).inv.app pt(z,r) = eqToHom e := by
    refine ⟨Functor.congr_obj hd pt(z,r), ?_⟩
    exact eqToHom_app hd pt(z,r)
  refine ⟨⟨D, S, eqToIso hS.symm, hT, hC, pr, eqToIso h.symm, zero, j, eqToIso hd.symm, ht⟩, ?_⟩
  dsimp only
  exact ⟨hsc, hp, hj, hz⟩

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Lift the section comparisons to action comparison maps with the prescribed coordinates, acted-on projections and zero components. -/
theorem normalSectionComparisonMaps {Base : Scheme.{0}}
    {X N : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X (schemeStack Base)}
    {π : StackInGroupoids.Hom N X}
    (act : HodgeAtoms.Cones.PointedContractingA1Action X N π p)
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ Fbig.CoGrothendieck) [E.IsEquivalence]
    (hE : E ⋙ Pseudofunctor.CoGrothendieck.forget Fbig ⋙ Over.forget Base =
      Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
    (m : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack (X := Fbig) P).CoGrothendieck)
    (h : m.functor ⋙ map (totalStackProj P) = map π ⋙ E) :
      let n := m.functor ⋙ totalStackComparison P
      ∀ (s : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) →
          (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj.obj
            (op (n.obj z).base.base))
        (c : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
          let y := n.obj z
          n.obj ⟨z.base, (act.m z.base r).obj z.fiber⟩ ≅
            ⟨y.base, (L.scalar y.base (s z r)).obj y.fiber⟩)
        (z0 : ∀ z : N.toSchPseudofunctor.CoGrothendieck,
          let y := n.obj z
          n.obj ⟨z.base, (act.zeroSection.app ⟨op z.base⟩).toFunctor.obj
            ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅
            ⟨y.base, @MonoidalCategoryStruct.tensorUnit (P.obj ⟨op y.base⟩) _
              (L.monoidal y.base).toMonoidalCategoryStruct⟩)
        (zero : map act.zeroSection ⋙ m.functor ≅ E ⋙ map (scalarZeroSection L)),
        (∀ z r, HEq (s z r).down r) →
        (∀ z, HEq (z0 z).hom ((totalStackComparison P).map
          (zero.hom.app ((map π).obj z) ≫
            (map (scalarZeroSection L)).map ((eqToIso h.symm).hom.app z)))) →
        normalGlobalScalarCoherence act L n s c z0 →
        ∃ C : IntrinsicConeActionComparisonMaps act L E m,
          let D := C.domain.functor
          let Q := map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
            (scalarProdSnd (R(Base)) Fbig) (totalStackProj P))
        (∀ z r, HEq (D.obj pt(z,r)).fiber.fst.1.as.down (s z r).down) ∧
        (∀ z r, ∃ e : Q.obj (D.obj pt(z,r)) = m.functor.obj z,
          C.actedOn.inv.app pt(z,r) = eqToHom e) ∧
        (∀ z r, HEq ((totalStackComparison P).map (C.action.hom.app pt(z,r))) (c z r).hom) ∧
        (∀ z, HEq (z0 z).hom ((totalStackComparison P).map
          (C.zero.hom.app ((map π).obj z) ≫
            (map (scalarZeroSection L)).map (C.projection.hom.app z)))) := by
  intro n s c z0 zero hs hz hc
  have hm : m.functor ⋙ forget (totalStack P) ⋙ Over.forget Base =
      forget N.toSchPseudofunctor := by
    change (m.functor ⋙ map (totalStackProj P)) ⋙ forget Fbig ⋙ Over.forget Base = _
    rw [h, Functor.assoc, hE]
    rfl
  obtain ⟨D,hd,ht,hcoord⟩ := actionDomain_equivalence_over π p (totalStackProj P) m.functor hm
  exact normalSectionComparisonOfDomain act L E hE m h D hd ht hcoord s c z0 zero hs hz hc

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Compare the pointed action with the native scalar action using the specified
section comparisons on the same strict total model. -/
theorem normalSmallIntrinsicComparison {Base : Scheme.{0}}
    {X N : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X (schemeStack Base)}
    {π : StackInGroupoids.Hom N X}
    (act : HodgeAtoms.Cones.PointedContractingA1Action X N π p)
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ Fbig.CoGrothendieck) [E.IsEquivalence]
    (hE : E ⋙ Pseudofunctor.CoGrothendieck.forget Fbig ⋙ Over.forget Base =
      Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
    (m : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack (X := Fbig) P).CoGrothendieck)
    (h : m.functor ⋙ map (totalStackProj P) = map π ⋙ E) :
      let n := m.functor ⋙ totalStackComparison P
      ∀ (s : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) →
          (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj.obj
            (op (n.obj z).base.base))
        (c : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
          let y := n.obj z
          n.obj ⟨z.base, (act.m z.base r).obj z.fiber⟩ ≅
            ⟨y.base, (L.scalar y.base (s z r)).obj y.fiber⟩)
        (z0 : ∀ z : N.toSchPseudofunctor.CoGrothendieck,
          let y := n.obj z
          n.obj ⟨z.base, (act.zeroSection.app ⟨op z.base⟩).toFunctor.obj
            ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅
            ⟨y.base, @MonoidalCategoryStruct.tensorUnit (P.obj ⟨op y.base⟩) _
              (L.monoidal y.base).toMonoidalCategoryStruct⟩)
        (zero : map act.zeroSection ⋙ m.functor ≅ E ⋙ map (scalarZeroSection L)),
        (∀ z r, HEq (s z r).down r) →
        (∀ z, HEq (z0 z).hom ((totalStackComparison P).map
          (zero.hom.app ((map π).obj z) ≫
            (map (scalarZeroSection L)).map ((eqToIso h.symm).hom.app z)))) →
        normalGlobalScalarCoherence act L n s c z0 →
        normalGlobalScalarUnitMulCoherence act L n s c →
        ∃ C : IntrinsicConeActionComparisonMaps act L E m,
          intrinsicConeScalarUnitZeroComparison C ∧ intrinsicConeScalarMulComparison C := by
  intro n s c z0 zero hs hz hc hu
  obtain ⟨C,hsc,hp,hj,hzero⟩ := normalSectionComparisonMaps act L E hE m h s c z0 zero hs hz hc
  exact ⟨C, normalSectionActionLaws act L m C s c z0 hs hsc hp hj hzero hc hu⟩

end HodgeAtoms.Stack
