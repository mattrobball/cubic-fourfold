module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.PrivateChow.FieldSpaceSituation
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.RepresentedChowSituation
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.RepresentedCycles
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.RepresentedProperPushforward
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
public import TauCeti.AlgebraicGeometry.ResidueField

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TopologicalSpace

attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

namespace HodgeAtoms.Stack

universe u

/-- For a scheme over a field, viewed in the dimension situation of the field, the
δ-dimension of an integral closed subspace of its represented space is the height of its
generic scheme point. -/
@[blueprint "space_represented_delta_dimension_height"]
theorem represented_delta_dimension_height
    (K : Type u) [Field K] (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hk : B.Contains (Spec (CommRingCat.of K)))
    (T : Scheme.{u}) (hT : B.Contains T) (sT : T ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType sT]
    (a : Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hk hT sT ⟶
      Stacks.AlgebraicGeometry.Space.baseObject K B hk)
    (ha : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (Spec (CommRingCat.of K)) hk).map a = sT)
    (W : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace B (Spec (CommRingCat.of K)) hk
      (yoneda.obj (Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hk hT sT))) :
    Stacks.AlgebraicGeometry.Space.deltaDimension (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk)
        (yoneda.map a) W =
      ((Order.height (W.schemeGenericPoint B (Spec (CommRingCat.of K)) hk
        (Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hk hT sT))).toNat : ℤ) := by
  classical
  letI : Algebra K (T.residueField
      (W.schemeGenericPoint B (Spec (CommRingCat.of K)) hk
        (Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hk hT sT))) :=
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ sT.appTop ≫
      T.Γevaluation _).hom.toAlgebra
  have htg : Stacks.AlgebraicGeometry.Space.pointsToScheme B (Spec (CommRingCat.of K)) hk
        (Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hk hT sT)
        (W.ambientGenericPoint B (Spec (CommRingCat.of K)) hk) =
      W.schemeGenericPoint B (Spec (CommRingCat.of K)) hk
        (Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hk hT sT) :=
    (Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.schemeGenericPoint_eq_pointsToScheme
      B (Spec (CommRingCat.of K)) hk W).symm
  have hgen : IsGenericPoint (W.ambientGenericPoint B (Spec (CommRingCat.of K)) hk)
      (Stacks.AlgebraicGeometry.Space.subspacePointSet B (Spec (CommRingCat.of K)) hk
        (yoneda.obj (Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hk hT sT)) W.subspace) :=
    Stacks.AlgebraicGeometry.Space.isGenericPoint_pointsMap_genericPoint B
      (Spec (CommRingCat.of K)) hk
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B _ hk _) W
  have hδ : Stacks.AlgebraicGeometry.Space.deltaDimension
        (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk) (yoneda.map a) W =
      (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).deltaValue (yoneda.map a)
        (W.ambientGenericPoint B (Spec (CommRingCat.of K)) hk) :=
    Stacks.AlgebraicGeometry.Space.deltaDimension_eq_of_isGenericPoint
      (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk) (yoneda.map a)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B _ hk _) W _ hgen
  have hlft : Stacks.AlgebraicGeometry.Space.IsLocallyOfFiniteType B (Spec (CommRingCat.of K)) hk
      (yoneda.map a) :=
    (Stacks.AlgebraicGeometry.Space.isLocallyOfFiniteType_yoneda_map_iff B _ hk a).2
      (ha.symm ▸ inferInstance)
  have htr := Stacks.AlgebraicGeometry.Space.hasTranscendenceDegreeAt_yoneda_map B
    (Spec (CommRingCat.of K)) hk a (W.ambientGenericPoint B (Spec (CommRingCat.of K)) hk)
  rw [ha, htg] at htr
  have hval := Stacks.AlgebraicGeometry.Space.inducedDimensionValue_eq B
    (Spec (CommRingCat.of K)) hk (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B _ hk _)
    (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).isAlgebraicSpace
    (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).delta.toFun (yoneda.map a) hlft _ _ htr
  have hδfun : (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).delta.toFun
      (Stacks.AlgebraicGeometry.Space.pointsMap B (Spec (CommRingCat.of K)) hk
        (yoneda.obj (Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hk hT sT)) (yoneda.map a)
        (W.ambientGenericPoint B (Spec (CommRingCat.of K)) hk)) = 0 :=
    Stacks.AlgebraicGeometry.Space.fieldSpaceSituation_delta K B hk _
  have hfin : (Cardinal.toENat (Stacks.Chow.residueTrdeg sT
      (W.schemeGenericPoint B (Spec (CommRingCat.of K)) hk
        (Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hk hT sT)))).toNat =
      (Stacks.Chow.residueTrdeg sT
        (W.schemeGenericPoint B (Spec (CommRingCat.of K)) hk
          (Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hk hT sT))).toNat := by
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1
      (Stacks.Chow.residueTrdeg_lt_aleph0 sT _)
    rw [hm]; simp
  have htrdeg : Stacks.Chow.residueTrdeg sT
        (W.schemeGenericPoint B (Spec (CommRingCat.of K)) hk
          (Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hk hT sT)) =
      Algebra.trdeg K (T.residueField
        (W.schemeGenericPoint B (Spec (CommRingCat.of K)) hk
          (Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hk hT sT))) := by
    unfold Stacks.Chow.residueTrdeg
    letI : Algebra ((Spec (CommRingCat.of K)).residueField
        (sT (W.schemeGenericPoint B (Spec (CommRingCat.of K)) hk
          (Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hk hT sT))))
        (T.residueField
          (W.schemeGenericPoint B (Spec (CommRingCat.of K)) hk
            (Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hk hT sT))) :=
      (sT.residueFieldMap _).hom.toAlgebra
    refine Stacks.Algebra.trdeg_eq_of_ringEquiv
      ((Scheme.Spec.residueFieldIsoOfField _).commRingCatIsoToRingEquiv)
      (RingEquiv.refl _) ?_
    intro c
    obtain ⟨a0, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      ((Spec (CommRingCat.of K)).Γevaluation _)).2 c
    have h7 := AlgebraicGeometry.Scheme.Hom.residueFieldCongr_inv_residueFieldMap_Γevaluation
      (x := W.schemeGenericPoint B (Spec (CommRingCat.of K)) hk
        (Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hk hT sT))
      (y := sT (W.schemeGenericPoint B (Spec (CommRingCat.of K)) hk
        (Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hk hT sT))) sT rfl a0
    simp at h7
    change (sT.residueFieldMap _).hom ((Spec (CommRingCat.of K)).Γevaluation _ a0) = _
    rw [h7]
    have he : ((Scheme.Spec.residueFieldIsoOfField
          (sT (W.schemeGenericPoint B (Spec (CommRingCat.of K)) hk
            (Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hk hT sT)))).commRingCatIsoToRingEquiv)
        ((Spec (CommRingCat.of K)).Γevaluation
          (sT (W.schemeGenericPoint B (Spec (CommRingCat.of K)) hk
            (Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hk hT sT))) a0) =
        (Scheme.ΓSpecIso (CommRingCat.of K)).hom a0 := by
      show ((asIso ((Spec (CommRingCat.of K)).Γevaluation
          (sT (W.schemeGenericPoint B (Spec (CommRingCat.of K)) hk
            (Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hk hT sT))))).symm ≪≫
        Scheme.ΓSpecIso (CommRingCat.of K)).hom _ = _
      simp
    change _ = ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ sT.appTop ≫
      T.Γevaluation _).hom
      (((Scheme.Spec.residueFieldIsoOfField _).commRingCatIsoToRingEquiv)
        ((Spec (CommRingCat.of K)).Γevaluation _ a0))
    rw [he]
    simp
  have hheight : Order.height (W.schemeGenericPoint B (Spec (CommRingCat.of K)) hk
        (Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hk hT sT)) =
      (Algebra.trdeg K (T.residueField
        (W.schemeGenericPoint B (Spec (CommRingCat.of K)) hk
          (Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hk hT sT)))).toNat := by
    have hh1 := TauCeti.height_eq_topologicalKrullDim_closure_singleton
      (W.schemeGenericPoint B (Spec (CommRingCat.of K)) hk
        (Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hk hT sT))
    have hh2 := Stacks.AlgebraicGeometry.topologicalKrullDim_closure_singleton_eq_trdeg K T sT
      (W.schemeGenericPoint B (Spec (CommRingCat.of K)) hk
        (Stacks.AlgebraicGeometry.siteObject B (Spec (CommRingCat.of K)) hk hT sT))
    rw [hh2] at hh1
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1
      (htrdeg ▸ Stacks.Chow.residueTrdeg_lt_aleph0 sT _)
    rw [hm] at hh1
    simp at hh1
    rw [hm]
    exact_mod_cast hh1
  rw [hδ]
  show Stacks.AlgebraicGeometry.Space.inducedDimensionValue B (Spec (CommRingCat.of K)) hk
      (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K B hk).delta.toFun (yoneda.map a)
      (W.ambientGenericPoint B (Spec (CommRingCat.of K)) hk) = _
  rw [hval, hδfun, zero_add, hfin, htrdeg, hheight]
  simp

end HodgeAtoms.Stack
