module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwines

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.action_domain_map

import TauCeti.CategoryTheory.EqToHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_section_projection.components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_section_projection.glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_section_projection.points

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack Limits TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


open Pseudofunctor.CoGrothendieck (map mapCompIso)
open HodgeAtoms.Cones
set_option quotPrecheck false

local notation "fibre(" Z ", " T ")" => (Z).toSchPseudofunctor.obj ⟨op T⟩
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "pullScalar(" A ", " q ", " p ", " f ", " c ", " x ")" =>
  scalarActionPullbackAt q p (A).action f c ((A).restrictSection f c) x

set_option cleanup.letToHave false in
theorem nativeLift_sectionProjectionEquation {Base : Scheme.{0}}
    {Y : StackInGroupoids.{0}} {p : StackInGroupoids.Hom Y (schemeStack Base)}
    {X : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (bc : Y.toSchPseudofunctor.CoGrothendieck ⥤ X.CoGrothendieck) [bc.IsEquivalence]
    {N V : StackInGroupoids.{0}}
    {πN : StackInGroupoids.Hom N Y}
    {πV : StackInGroupoids.Hom V Y}
    (A : Cones.PointedContractingA1Action Y N πN p)
    (B : Cones.PointedContractingA1Action Y V πV p) :
    let R : Sheaf J CommRingCat.{1} := ⟨_, hR⟩
    ∀ {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{1,2}}
      (a : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck)
      (b : V.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Q).CoGrothendieck)
      (LP : StructureSheafLinearPicardStack J R P)
      (LQ : StructureSheafLinearPicardStack J R Q),
      ∀ (ca : IntrinsicConeActionComparisonMaps A LP bc a),
      ∀ (cb : IntrinsicConeActionComparisonMaps B LQ bc b),
      ∀ (M : PicardStackMorphism P Q
        (fun z => LP.monoidal z.as.unop) (fun z => LQ.monoidal z.as.unop)
        (fun z => LP.symmetric z.as.unop) (fun z => LQ.symmetric z.as.unop)
        (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f)),
      ∀ φ : N.toSchPseudofunctor ⟶ V.toSchPseudofunctor,
      ∀ τ : Pseudofunctor.CoGrothendieck.map φ ⋙ b.functor ≅
        a.functor ⋙ Pseudofunctor.CoGrothendieck.map (totalStackMorphism M.toStrongTrans),
  ∀ σ : φ ≫ πV ≅ πN,
  let f := map (totalStackMorphism M.toStrongTrans)
  let g := HodgeAtoms.actionDomainMapOfOver (πX := p) φ σ
  let r := (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj
  let d := map (scalarDomainMorphism (R := r) M.toStrongTrans)
  let pr := map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1} (scalarProdSnd r X) (totalStackProj Q))
  let q := map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
    (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p) πN)
  ∀ δ : ca.domain.functor ⋙ d ≅ map g ⋙ cb.domain.functor,
    (∀ x, pr.map (δ.hom.app x) =
      f.map (ca.actedOn.inv.app x) ≫ τ.inv.app (q.obj x) ≫ cb.actedOn.hom.app ((map g).obj x)) →
  ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : fibre(N, T)),
  let x := (Pseudofunctor.CoGrothendieck.ι (actionDomain Y N πN p) T).obj
    ((scalarSectionOnTest πN p T s).obj z)
  let y := (Pseudofunctor.CoGrothendieck.ι (actionDomain Y V πV p) T).obj
    ((scalarSectionOnTest πV p T s).obj (atTest(φ, T).obj z))
  ∀ k : (map g).obj x ≅ y,
  let qV := map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
    (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p) πV)
  HEq (qV.map k.hom) (𝟙 ((Pseudofunctor.CoGrothendieck.ι V.toSchPseudofunctor T).obj
    (atTest(φ, T).obj z))) →
  let i := Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor T
  let j := Pseudofunctor.CoGrothendieck.ι V.toSchPseudofunctor T
  let u := intrinsicConeActionCompareAt ca T s z
  let v := intrinsicConeActionCompareAt cb T s (atTest(φ, T).obj z)
  ∃ e : d.obj u.point ≅ v.point,
    HEq e (δ.app x ≪≫ cb.domain.functor.mapIso k) ∧
    pr.map e.hom = f.map u.projection.inv ≫ τ.inv.app (i.obj z) ≫ v.projection.hom := by
  refine fun {P Q} a b LP LQ ca cb M φ τ σ δ hδ T s z k hk => ?_
  have hU := comparisonPoint_components (intrinsicConeActionCompareAt_eq ca T s z)
  have hV := comparisonPoint_components
    (intrinsicConeActionCompareAt_eq cb T s (atTest(φ, T).obj z))
  have hz := sectionPoint_snd (p := p) πN T s z
  have hy := sectionPoint_snd (p := p) πV T s (atTest(φ, T).obj z)
  refine coGrothendieck_projectionGlue (H := totalStack Q) ?hU ?hV _ _ ?hm
    (hδ ((Pseudofunctor.CoGrothendieck.ι (actionDomain Y N πN p) T).obj
      ((scalarSectionOnTest πN p T s).obj z))) HEq.rfl ?hA ?hG HEq.rfl ?hA₁ ?hB ?hD ?hG₁
      ?hp ?ht ?hc
  case hU => exact congrArg _ hU.1
  case hV => exact hV.1
  case hm => rfl
  case hA => rfl
  case hG => rfl
  case hA₁ => exact congrArg _ (comp_obj_eq _ _ hU.1)
  case hB => exact congrArg _ (congrArg _ hz)
  case hD => exact congrArg _ hz
  case hG₁ => exact congrArg _ hV.1.symm
  case hp =>
    apply CategoryTheory.Functor.map_heq
    case hX => exact comp_obj_eq _ _ hU.1
    case hY => exact congrArg _ hz
    case h =>
      apply natIso_inv_heq
      case hA => exact (congrArg _ hz).symm
      case hB => exact congrArg _ hU.1
      case h => exact hU.2
  case ht =>
    apply natTrans_app_heq
    exact hz
  case hc =>
    apply coGrothendieck_naturality_of_identity cb.actedOn k
    case hw => exact (actionDomainMap_obj_snd φ σ _).trans (congrArg _ hz)
    case hy => exact hy
    case hk => exact hk
    case hD => exact congrArg _ hy
    case hG => exact comp_obj_eq _ _ hV.1
    case hc =>
      apply natIso_hom_heq
      case hA => exact (congrArg _ hy).symm
      case hB => exact congrArg _ hV.1
      case h => exact hV.2
    case hD₀ => rfl
    case hc₀ => exact HEq.rfl

end HodgeAtoms.Stack
