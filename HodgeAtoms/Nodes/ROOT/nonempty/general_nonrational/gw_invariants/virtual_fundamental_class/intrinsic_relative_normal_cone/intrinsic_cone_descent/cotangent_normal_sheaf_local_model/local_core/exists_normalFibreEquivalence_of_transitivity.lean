module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.exists_normalFibreEquivalence_of_roof

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.signedHomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.twoTermPullback

public section

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

universe w

set_option backward.isDefEq.respectTransparency false in
/-- The transitivity comparison and a signed dual homology comparison identify the quotient fibres. -/
theorem exists_normalFibreEquivalence_of_transitivity
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D)
    [∀ Z : Over V, HasWeakSheafify ((K.over V).over Z) (Type w)]
    [∀ Z : Over V, ((K.over V).over Z).WEqualsLocallyBijective (Type w)]
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
    (v : Sheaf.RingedToposMorphism R T)
    (rEt : Sheaf.RingedToposMorphism R (R.over U))
    (rFl : Sheaf.RingedToposMorphism T (T.over V))
    (vSlice : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    [(Sheaf.modulePullback (R.over U) (T.over V) vSlice).Additive]
    (square : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rEt vSlice) (Sheaf.RingedToposMorphism.comp v rFl))
    (restrictionEt : Sheaf.modulePullback R (R.over U) rEt ≅
      SheafOfModules.overFunctor (ringCatSheaf R) U)
    (restrictionFl : Sheaf.modulePullback T (T.over V) rFl ≅
      SheafOfModules.overFunctor (ringCatSheaf T) V)
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)]
    [(SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).Additive]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)]
    [(SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).Additive]
    (L : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))
    (Krep : CochainComplex (SheafOfModules.{w} (ringCatSheaf T)) ℤ)
    {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (dFl : M ⟶ G)
    (eFl : rFl.geometric.L ≅ K.overPullback (Type w) V)
    (hStruct :
      (Sheaf.RingedToposMorphism.underlyingInverseImageIdentification rFl.geometric).hom.app T ≫
        (sheafCompose (K.over V) (forget CommRingCat.{w})).map rFl.structureMap =
      eFl.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj T)) :
    let OU := T.over V
    let FlU := SheafOfModules.{w} (ringCatSheaf OU)
    let dualArrow := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ FlU)).map dFl.op)
    let EtU := SheafOfModules.{w} (ringCatSheaf (R.over U))
    let restrictEt := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf R)) (C₂ := EtU)
    let dEt := (Sheaf.moduleDirectImage vSlice).map dFl
    let LU := restrictEt.obj L
    NormalChartTransitivityData dEt LU →
    letI := derived_monoidal_structure T
    let pulledL := (Sheaf.ringedToposTotalLeftPullback R T v).obj L
    let chosenDual : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (@ihom _ _ _ pulledL ((derivedSheafMonoidalClosedData T).closed pulledL)).obj (𝟙_ _)
    let globalTrunc := (goodTruncationArrow _).obj Krep
    Krep = (DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf T))).objPreimage chosenDual →
    IsIso ((Sheaf.modulePullbackDirectImageCounit (R.over U) (T.over V) vSlice).app M) →
    IsIso ((Sheaf.modulePullbackDirectImageCounit (R.over U) (T.over V) vSlice).app G) →
    PreservesFiniteLimits (tensorLeft ((Sheaf.moduleDirectImage vSlice).obj G)) →
    IsIso ((DerivedCategory.TStructure.t.truncLE 1).map (derivedDualEvaluation (T.over V)
      ((cochainDoubleFunctor FlU (-1)).obj (Arrow.mk dFl)))) →
      let g := (SheafOfModules.toSheaf (ringCatSheaf T)).mapArrow.obj globalTrunc
      let a := (SheafOfModules.toSheaf (ringCatSheaf OU)).mapArrow.obj dualArrow
      ∀ Z : Over V, Nonempty (CategoryTheory.Equivalence
        ((abelianQuotientStack K g.left g.right g.hom).obj ⟨op Z.left⟩)
        ((abelianQuotientStack (K.over V) a.left a.right a.hom).obj ⟨op Z⟩)) := by
  intro OU FlU dualArrow EtU restrictEt dEt LU chart pulledL chosenDual globalTrunc hRep
    hM hG flat eval g a Z
  have hp := isIso_truncGE_twoTermPullback (R.over U) (T.over V) vSlice dEt
  obtain ⟨_, _, _, _, _, _, W, l, r, _, hl, hr, _⟩ :=
    exists_normalChartDerivedRoof U V R T v rEt rFl vSlice square restrictionEt restrictionFl
      L Krep dFl eFl hStruct chart hRep (fun θ hθ => by
        have h := isSignedTwoTermDualMap_homology U V R T vSlice dFl θ hθ hM hG hp eval
        exact ⟨h 0 (by decide), h 1 le_rfl⟩)
  exact exists_normalFibreEquivalence_of_roof T V globalTrunc dualArrow W l r hl hr Z

end HodgeAtoms.Stack.CotangentLocal
