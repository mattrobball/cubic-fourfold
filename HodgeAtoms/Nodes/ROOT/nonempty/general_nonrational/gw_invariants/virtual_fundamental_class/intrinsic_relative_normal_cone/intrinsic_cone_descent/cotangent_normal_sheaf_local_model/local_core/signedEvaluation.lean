module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.signedPrecomp

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)


namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (U : C) (V : D)
  [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
  (vU : Sheaf.RingedToposMorphism (R.over U) (T.over V))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
  [(Sheaf.modulePullback (R.over U) (T.over V) vU).Additive]

set_option backward.isDefEq.respectTransparency false in
/-- After precomposition with the conormal map, the signed dual comparison
is evaluation via the canonical signed dual arrow isomorphism. -/
theorem isSignedTwoTermDualMap_evaluation {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (d : M ⟶ G)
    (hP : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero
      (((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (T.over V))) (-1)).obj (Arrow.mk d)).X i)) :
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let RHom : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))) :=
      (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let Dslice : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U))))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))) :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vU).op ⋙ RHom
    let Pet := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (R.over U))) (-1)).obj
      (Arrow.mk ((Sheaf.moduleDirectImage vU).map d))
    let Pfl := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (T.over V))) (-1)).obj (Arrow.mk d)
    ∀ (θ : DerivedCategory.Q.obj ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (T.over V))) 0).obj
          (Arrow.mk ((MonoidalClosed.internalHom.flip.obj
            (𝟙_ (SheafOfModules.{w} (ringCatSheaf (T.over V))))).map d.op))) ⟶
        Dslice.obj (op (DerivedCategory.Q.obj Pet))),
      isSignedTwoTermDualMap U V R T vU d θ →
        ∃ Ξ : TwoTermDualData (R.over U) (T.over V) vU d,
          let y := (Sheaf.ringedToposPullbackCochainComparison (R.over U) (T.over V) vU).app Pet ≫
            DerivedCategory.Q.map Ξ.counitChain
          ∀ {X : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))}
            (m : X ⟶ DerivedCategory.Q.obj Pet),
          θ ≫ Dslice.map m.op =
            DerivedCategory.Q.map (sheafCochainDualArrowIso (T.over V) (Arrow.mk d) hP).inv ≫
            derivedDualEvaluation (T.over V) Pfl ≫
              (pre ((Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vU).map m ≫ y)).app (𝟙_ _) := by
  intro RHom Dslice Pet Pfl θ hθ
  obtain ⟨Ξ, hΞ⟩ := isSignedTwoTermDualMap_precomp U V R T vU d θ hθ
  refine ⟨Ξ, ?_⟩
  intro y X m
  have hc := hΞ m
  rw [TwoTermDualData.dualIso_eq _ _ vU d Ξ hP] at hc
  exact hc

end HodgeAtoms.Stack
