module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.doubleRoofQuotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.derivedRoof
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor

public noncomputable section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

universe w

set_option backward.isDefEq.respectTransparency false in
/-- A roof of quasi-isomorphisms on the slice identifies the chart quotient with
the global quotient on each test over the chart. -/
theorem exists_normalFibreEquivalence_of_roof {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} (O : Sheaf J CommRingCat.{w}) (U : C)
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    [HasSheafify (J.over U) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (O.over U)))]
    (t : Arrow (SheafOfModules.{w} (ringCatSheaf O)))
    (a W : Arrow (SheafOfModules.{w} (ringCatSheaf (O.over U))))
    (l : W ⟶ a) (r : W ⟶ (SheafOfModules.overFunctor (ringCatSheaf O) U).mapArrow.obj t)
    (hl : IsIso ((cochainDoubleFunctor _ 0 ⋙ DerivedCategory.Q).map l))
    (hr : IsIso ((cochainDoubleFunctor _ 0 ⋙ DerivedCategory.Q).map r)) (Z : Over U) :
    let g := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj t
    let b := (SheafOfModules.toSheaf (ringCatSheaf (O.over U))).mapArrow.obj a
    Nonempty (CategoryTheory.Equivalence
      ((abelianQuotientStack J g.left g.right g.hom).obj ⟨op Z.left⟩)
      ((abelianQuotientStack (J.over U) b.left b.right b.hom).obj ⟨op Z⟩)) := by
  intro g b
  let L := (SheafOfModules.toSheaf (ringCatSheaf (O.over U))).mapArrow.map l
  let R := (SheafOfModules.toSheaf (ringCatSheaf (O.over U))).mapArrow.map r
  let res := (J.over U).overPullback AddCommGrpCat.{w} Z
  let A := QuotientObject.pushforward (J := (J.over U).over Z) (res.map L.left) (res.map L.right)
    (res.map_commSq (CommSq.mk L.w.symm)).w
  let B := QuotientObject.pushforward (J := (J.over U).over Z) (res.map R.left) (res.map R.right)
    (res.map_commSq (CommSq.mk R.w.symm)).w
  let S := ((abelianQuotientStackSliceRestriction J g.left g.right g.hom U).app ⟨op Z⟩).toFunctor
  have : A.IsEquivalence := double_pushforward_isEquivalence (O.over U) l hl Z
  have : B.IsEquivalence := double_pushforward_isEquivalence (O.over U) r hr Z
  have : S.IsEquivalence :=
    abelianQuotientStackSliceRestriction_app_isEquivalence J g.left g.right g.hom U Z
  exact ⟨(S.asEquivalence.trans B.asEquivalence.symm).trans A.asEquivalence⟩

end HodgeAtoms.Stack.CotangentLocal
