module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.scalarRoof
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isPicardQuotientSliceComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardOfSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalModuleActionOfTotal

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map ι)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option backward.isDefEq.respectTransparency false in
def IsLinearQuotientSlice {C : Type 1} [SmallCategory C]
    {J : GrothendieckTopology C} (O : Sheaf J CommRingCat.{1}) (q : C)
    [J.HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [(J.over q).HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [∀ W : Over q, HasWeakSheafify ((J.over q).over W) (Type 1)]
    [∀ W : Over q, ((J.over q).over W).WEqualsLocallyBijective (Type 1)]
    (d : Arrow (SheafOfModules.{1} (ringCatSheaf O)))
    (a : Arrow (SheafOfModules.{1} (ringCatSheaf (O.over q)))) :
    let t := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d
    let v := (SheafOfModules.toSheaf (ringCatSheaf (O.over q))).mapArrow.obj a
    (abelianQuotientStack (J.over q) v.left v.right v.hom ⟶
      (Over.forget q).op.toPseudofunctor.comp (abelianQuotientStack J t.left t.right t.hom)) →
      Prop := by
  intro t v c
  let M := (moduleQuotient_linearPicard (O.over q) a.hom).choose
  let d' := (SheafOfModules.overFunctor.{1} (ringCatSheaf O) q).mapArrow.obj d
  let N := (moduleQuotient_linearPicard (O.over q) d'.hom).choose
  let v' := (SheafOfModules.toSheaf (ringCatSheaf (O.over q))).mapArrow.obj d'
  let r := abelianQuotientStackSliceRestriction J t.left t.right t.hom q
  exact ∃ H : PicardStackMorphism
      (abelianQuotientStack (J.over q) v.left v.right v.hom)
      (abelianQuotientStack (J.over q) v'.left v'.right v'.hom)
      (fun W => M.monoidal W.as.unop) (fun W => N.monoidal W.as.unop)
      (fun W => M.symmetric W.as.unop) (fun W => N.symmetric W.as.unop)
      (fun f => M.restrictionMonoidal f) (fun f => N.restrictionMonoidal f),
    Nonempty (PicardStackScalarCompatibility M N H) ∧ Nonempty (c ≫ r ≅ H.toStrongTrans)

end HodgeAtoms.Stack.CotangentLocal
