module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.GlobalRestriction
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_cochain_pullback_map
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_low_naturality
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_high_naturality
@[expose] public section
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular
open scoped Manifold ContDiff
open HodgeAtoms.SheafSingular
namespace HodgeAtoms.SheafSingular

set_option backward.isDefEq.respectTransparency false in
/-- Every value of the six-stage comparison map has a cocycle representative. -/
private theorem homComplex_pullback_cohomologyClass_representative {Z : TopCat.{0}}
    (k : ℕ) (a : Cohomology ℤ Z k) :
    let SZ := (singularCochainSheafComplex ℤ Z).extend ComplexShape.embeddingUpNat
    let AZ := (CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat.{0} Z) 0).obj
      (TopCat.Sheaf.const Z (AddCommGrpCat.of ℤ))
    let mkClass (W : TopCat.{0}) (x : Cohomology ℤ W k) :
        CochainComplex.HomComplex.CohomologyClass
          ((CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat.{0} W) 0).obj
            (TopCat.Sheaf.const W (AddCommGrpCat.of ℤ)))
          ((singularCochainSheafComplex ℤ W).extend ComplexShape.embeddingUpNat) (k : ℤ) :=
      let FW := TopCat.Sheaf.forget AddCommGrpCat W
      let EW := (evaluation (Opens W)ᵒᵖ AddCommGrpCat).obj (.op ⊤)
      let GW := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor W
      let : FW.Additive := (fun (U : TopCat.{0}) => (inferInstance :
        (TopCat.Sheaf.forget AddCommGrpCat.{0} U).Additive)) W
      let : EW.Additive := by dsimp [EW]; infer_instance
      let : GW.Additive := (fun (U : TopCat.{0}) => (inferInstance :
        (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor U).Additive)) W
      let eComp : FW ⋙ EW ≅ GW := Iso.refl _
      let eΓ : TopCat.Sheaf.globalSectionsComplexInt W
            ((singularCochainSheafComplex ℤ W).extend ComplexShape.embeddingUpNat) ≅
          (globalSingularCochainSheafComplex ℤ W).extend ComplexShape.embeddingUpNat :=
        HomologicalComplex.mapExtendCanonicalIso GW (singularCochainSheafComplex ℤ W)
            ComplexShape.embeddingUpNat ≪≫
          (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).mapIso
            ((Functor.mapHomologicalComplexCompIso eComp (ComplexShape.up ℕ)).app
              (singularCochainSheafComplex ℤ W)).symm
      let e₁ := ordinarySingularCohomologyEquivGlobalRaw ℤ W k
      let e₂ := (HomologicalComplex.homologyMap (topOpenToGlobalSingularCochainSheafComplex ℤ W) k).hom
      let e₃ := ((globalSingularCochainSheafComplex ℤ W).extendHomologyIso
        ComplexShape.embeddingUpNat (j := k) (j' := (k : ℤ)) rfl).symm.addCommGroupIsoToAddEquiv
      let e₄ := (HomologicalComplex.homologyMapIso eΓ (k : ℤ)).symm.addCommGroupIsoToAddEquiv
      let e₅ := (HomologicalComplex.homologyMapIso
        (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections W
          ((singularCochainSheafComplex ℤ W).extend ComplexShape.embeddingUpNat))
          (k : ℤ)).symm.addCommGroupIsoToAddEquiv
      let e₆ := CochainComplex.HomComplex.homologyAddEquiv
        ((CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat.{0} W) 0).obj
          (TopCat.Sheaf.const W (AddCommGrpCat.of ℤ)))
        ((singularCochainSheafComplex ℤ W).extend ComplexShape.embeddingUpNat) (k : ℤ)
      e₆ (e₅ (e₄ (e₃ (e₂ (e₁ x)))))
    ∃ (zZ : CochainComplex.HomComplex.Cocycle AZ SZ (k : ℤ)),
      CochainComplex.HomComplex.CohomologyClass.mk zZ = mkClass Z a := by
  intro SZ AZ mkClass
  exact CochainComplex.HomComplex.CohomologyClass.mk_surjective (mkClass Z a)


set_option backward.isDefEq.respectTransparency false in
/-- Pullback of a representative carries the canonical source class to the canonical target class. -/
private theorem homComplex_pullback_homologyClass_naturality {Y' Z' : TopCat.{0}} (g : Y' ⟶ Z')
    [(TopCat.Sheaf.pullback AddCommGrpCat.{0} g).Additive] (k : ℕ) (a : Cohomology ℤ Z' k) :
    let F := TopCat.Sheaf.pullback AddCommGrpCat.{0} g
    let CY := TopCat.Sheaf AddCommGrpCat.{0} Y'
    let CZ := TopCat.Sheaf AddCommGrpCat.{0} Z'
    let SY := (singularCochainSheafComplex ℤ Y').extend ComplexShape.embeddingUpNat
    let SZ := (singularCochainSheafComplex ℤ Z').extend ComplexShape.embeddingUpNat
    let AY := (CochainComplex.singleFunctor CY 0).obj (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ))
    let AZ := (CochainComplex.singleFunctor CZ 0).obj (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))
    let e := Adjunction.leftAdjointUniq
      (((constantSheafAdj (Opens.grothendieckTopology Z') AddCommGrpCat.{0} isTerminalTop).comp
        (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} g)).ofNatIsoRight (Iso.refl _))
      (constantSheafAdj (Opens.grothendieckTopology Y') AddCommGrpCat.{0} isTerminalTop)
    let φA : AY ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ :=
      (CochainComplex.singleFunctor CY 0).map (e.inv.app (AddCommGrpCat.of ℤ)) ≫
        (F.mapCochainComplexSingleFunctor 0).inv.app (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))
    let mkClass (W : TopCat.{0}) (x : Cohomology ℤ W k) :
        CochainComplex.HomComplex.CohomologyClass
          ((CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat.{0} W) 0).obj
            (TopCat.Sheaf.const W (AddCommGrpCat.of ℤ)))
          ((singularCochainSheafComplex ℤ W).extend ComplexShape.embeddingUpNat) (k : ℤ) :=
      let FW := TopCat.Sheaf.forget AddCommGrpCat W
      let EW := (evaluation (Opens W)ᵒᵖ AddCommGrpCat).obj (.op ⊤)
      let GW := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor W
      let : FW.Additive := (fun (U : TopCat.{0}) => (inferInstance :
        (TopCat.Sheaf.forget AddCommGrpCat.{0} U).Additive)) W
      let : EW.Additive := by dsimp [EW]; infer_instance
      let : GW.Additive := (fun (U : TopCat.{0}) => (inferInstance :
        (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor U).Additive)) W
      let eComp : FW ⋙ EW ≅ GW := Iso.refl _
      let eΓ : TopCat.Sheaf.globalSectionsComplexInt W
            ((singularCochainSheafComplex ℤ W).extend ComplexShape.embeddingUpNat) ≅
          (globalSingularCochainSheafComplex ℤ W).extend ComplexShape.embeddingUpNat :=
        HomologicalComplex.mapExtendCanonicalIso GW (singularCochainSheafComplex ℤ W)
            ComplexShape.embeddingUpNat ≪≫
          (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).mapIso
            ((Functor.mapHomologicalComplexCompIso eComp (ComplexShape.up ℕ)).app
              (singularCochainSheafComplex ℤ W)).symm
      let e₁ := ordinarySingularCohomologyEquivGlobalRaw ℤ W k
      let e₂ := (HomologicalComplex.homologyMap (topOpenToGlobalSingularCochainSheafComplex ℤ W) k).hom
      let e₃ := ((globalSingularCochainSheafComplex ℤ W).extendHomologyIso
        ComplexShape.embeddingUpNat (j := k) (j' := (k : ℤ)) rfl).symm.addCommGroupIsoToAddEquiv
      let e₄ := (HomologicalComplex.homologyMapIso eΓ (k : ℤ)).symm.addCommGroupIsoToAddEquiv
      let e₅ := (HomologicalComplex.homologyMapIso
        (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections W
          ((singularCochainSheafComplex ℤ W).extend ComplexShape.embeddingUpNat))
          (k : ℤ)).symm.addCommGroupIsoToAddEquiv
      let e₆ := CochainComplex.HomComplex.homologyAddEquiv
        ((CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat.{0} W) 0).obj
          (TopCat.Sheaf.const W (AddCommGrpCat.of ℤ)))
        ((singularCochainSheafComplex ℤ W).extend ComplexShape.embeddingUpNat) (k : ℤ)
      e₆ (e₅ (e₄ (e₃ (e₂ (e₁ x)))))
    ∀ (zZ : CochainComplex.HomComplex.Cocycle AZ SZ (k : ℤ)),
      CochainComplex.HomComplex.CohomologyClass.mk zZ = mkClass Z' a →
      CochainComplex.HomComplex.CohomologyClass.mk
        (CochainComplex.HomComplex.Cocycle.equivHomShift
      (φA ≫ (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zZ) ≫
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso (k : ℤ)).hom.app SZ ≫
        (singularCochainSheafPullbackMap ℤ g)⟦(k : ℤ)⟧')) = mkClass Y' (cohomologyMap ℤ k g a) := by
  intro F CY CZ _SY SZ AY AZ e φA mkClass zZ hzZ
  have hlow : (HomologicalComplex.homologyMap
      (HomologicalComplex.extendMap
        (globalSingularSheafRestriction ℤ g :
          globalSingularCochainSheafComplex ℤ Z' ⟶
            globalSingularCochainSheafComplex ℤ Y')
        ComplexShape.embeddingUpNat) (k : ℤ)).hom
        ((((globalSingularCochainSheafComplex ℤ Z').extendHomologyIso
          ComplexShape.embeddingUpNat (j := k) (j' := (k : ℤ)) rfl).symm.addCommGroupIsoToAddEquiv)
          ((HomologicalComplex.homologyMap
            (topOpenToGlobalSingularCochainSheafComplex ℤ Z') k).hom
            (ordinarySingularCohomologyEquivGlobalRaw ℤ Z' k a))) =
      ((((globalSingularCochainSheafComplex ℤ Y').extendHomologyIso
          ComplexShape.embeddingUpNat (j := k) (j' := (k : ℤ)) rfl).symm.addCommGroupIsoToAddEquiv)
          ((HomologicalComplex.homologyMap
            (topOpenToGlobalSingularCochainSheafComplex ℤ Y') k).hom
            (ordinarySingularCohomologyEquivGlobalRaw ℤ Y' k
              (cohomologyMap ℤ k g a)))) :=
    ext_pullback_low_naturality g k a
  have hhigh := ext_pullback_high_naturality g (k : ℤ)
    ((((globalSingularCochainSheafComplex ℤ Z').extendHomologyIso
        ComplexShape.embeddingUpNat (j := k) (j' := (k : ℤ)) rfl).symm.addCommGroupIsoToAddEquiv)
        ((HomologicalComplex.homologyMap
          (topOpenToGlobalSingularCochainSheafComplex ℤ Z') k).hom
          (ordinarySingularCohomologyEquivGlobalRaw ℤ Z' k a))) zZ hzZ
  convert hhigh using 2
  exact hlow.symm


set_option backward.isDefEq.respectTransparency false in
/-- Given topological spaces `Y'` and `Z'` in universe `0`, a continuous map `g : Y' ⟶ Z'` whose
inverse-image functor `g^*` on sheaves of abelian groups is additive, a natural number `k`, and a
class `a ∈ H^k_sing(Z'; ℤ)`. For a topological space `W` in universe `0`, `A_W` is the degree-zero
cochain complex of the constant sheaf `ℤ_W` of integers and `S_W` is the `ℕ`-indexed integral
singular-cochain sheaf complex on `W` extended to a `ℤ`-indexed complex; the `HomComplex` is from
`A_W` to `S_W`. The canonical map `mkClass_W : H^k_sing(W; ℤ) → CohomologyClass A_W S_W k` is the
composite, in forward order, of: (1) `ordinarySingularCohomologyEquivGlobalRaw` to the degree-`k`
homology of the global raw singular-cochain complex of `W`; (2) the degree-`k` homology map induced
by `topOpenToGlobalSingularCochainSheafComplex` from the global raw singular-cochain complex to the
global singular-cochain sheaf complex of `W`; (3) the inverse of `extendHomologyIso` into the
`ℤ`-indexed extension; (4) the inverse of the degree-`k` homology isomorphism induced by the
canonical isomorphism `eΓ` from `Γ(W, S_W)` to the `ℤ`-indexed extension of the global
singular-cochain sheaf complex; (5) the inverse of the degree-`k` homology isomorphism induced by
`homComplexSingleIntegerIsoGlobalSections : HomComplex A_W S_W ≅ Γ(W, S_W)`; and (6)
`CochainComplex.HomComplex.homologyAddEquiv`. There exist cocycles `zZ` and `zY` with classes
`mkClass_{Z'} a` and `mkClass_{Y'} (g^* a)` such that the shifted morphism of `zY` equals the
composite, in forward order, of `φA : A_{Y'} → g^* A_{Z'}` (the degree-0 `singleFunctor` applied to
the inverse adjunction-uniqueness isomorphism `g^* ℤ_{Z'} ≅ ℤ_{Y'}` followed by the inverse
single-functor pullback comparison isomorphism), `g^*` applied to the shifted morphism of `zZ`, the
commutation of `g^*` with the `k`-th shift, and the `k`-th shift of
`singularCochainSheafPullbackMap ℤ g`. -/
@[blueprint "ext_pullback_homcomplex_cocycles"]
theorem homComplex_pullback_cohomologyClass {Y' Z' : TopCat.{0}} (g : Y' ⟶ Z')
    [(TopCat.Sheaf.pullback AddCommGrpCat.{0} g).Additive] (k : ℕ) (a : Cohomology ℤ Z' k) :
    let F := TopCat.Sheaf.pullback AddCommGrpCat.{0} g
    let CY := TopCat.Sheaf AddCommGrpCat.{0} Y'
    let CZ := TopCat.Sheaf AddCommGrpCat.{0} Z'
    let SY := (singularCochainSheafComplex ℤ Y').extend ComplexShape.embeddingUpNat
    let SZ := (singularCochainSheafComplex ℤ Z').extend ComplexShape.embeddingUpNat
    let AY := (CochainComplex.singleFunctor CY 0).obj (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ))
    let AZ := (CochainComplex.singleFunctor CZ 0).obj (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))
    let e := Adjunction.leftAdjointUniq
      (((constantSheafAdj (Opens.grothendieckTopology Z') AddCommGrpCat.{0} isTerminalTop).comp
        (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} g)).ofNatIsoRight (Iso.refl _))
      (constantSheafAdj (Opens.grothendieckTopology Y') AddCommGrpCat.{0} isTerminalTop)
    let φA : AY ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ :=
      (CochainComplex.singleFunctor CY 0).map (e.inv.app (AddCommGrpCat.of ℤ)) ≫
        (F.mapCochainComplexSingleFunctor 0).inv.app (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))
    let mkClass (W : TopCat.{0}) (x : Cohomology ℤ W k) :
        CochainComplex.HomComplex.CohomologyClass
          ((CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat.{0} W) 0).obj
            (TopCat.Sheaf.const W (AddCommGrpCat.of ℤ)))
          ((singularCochainSheafComplex ℤ W).extend ComplexShape.embeddingUpNat) (k : ℤ) :=
      let FW := TopCat.Sheaf.forget AddCommGrpCat W
      let EW := (evaluation (Opens W)ᵒᵖ AddCommGrpCat).obj (.op ⊤)
      let GW := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor W
      let : FW.Additive := (fun (U : TopCat.{0}) => (inferInstance :
        (TopCat.Sheaf.forget AddCommGrpCat.{0} U).Additive)) W
      let : EW.Additive := by dsimp [EW]; infer_instance
      let : GW.Additive := (fun (U : TopCat.{0}) => (inferInstance :
        (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor U).Additive)) W
      let eComp : FW ⋙ EW ≅ GW := Iso.refl _
      let eΓ : TopCat.Sheaf.globalSectionsComplexInt W
            ((singularCochainSheafComplex ℤ W).extend ComplexShape.embeddingUpNat) ≅
          (globalSingularCochainSheafComplex ℤ W).extend ComplexShape.embeddingUpNat :=
        HomologicalComplex.mapExtendCanonicalIso GW (singularCochainSheafComplex ℤ W)
            ComplexShape.embeddingUpNat ≪≫
          (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).mapIso
            ((Functor.mapHomologicalComplexCompIso eComp (ComplexShape.up ℕ)).app
              (singularCochainSheafComplex ℤ W)).symm
      let e₁ := ordinarySingularCohomologyEquivGlobalRaw ℤ W k
      let e₂ := (HomologicalComplex.homologyMap (topOpenToGlobalSingularCochainSheafComplex ℤ W) k).hom
      let e₃ := ((globalSingularCochainSheafComplex ℤ W).extendHomologyIso
        ComplexShape.embeddingUpNat (j := k) (j' := (k : ℤ)) rfl).symm.addCommGroupIsoToAddEquiv
      let e₄ := (HomologicalComplex.homologyMapIso eΓ (k : ℤ)).symm.addCommGroupIsoToAddEquiv
      let e₅ := (HomologicalComplex.homologyMapIso
        (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections W
          ((singularCochainSheafComplex ℤ W).extend ComplexShape.embeddingUpNat))
          (k : ℤ)).symm.addCommGroupIsoToAddEquiv
      let e₆ := CochainComplex.HomComplex.homologyAddEquiv
        ((CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat.{0} W) 0).obj
          (TopCat.Sheaf.const W (AddCommGrpCat.of ℤ)))
        ((singularCochainSheafComplex ℤ W).extend ComplexShape.embeddingUpNat) (k : ℤ)
      e₆ (e₅ (e₄ (e₃ (e₂ (e₁ x)))))
    ∃ (zZ : CochainComplex.HomComplex.Cocycle AZ SZ (k : ℤ))
      (zY : CochainComplex.HomComplex.Cocycle AY SY (k : ℤ)),
      CochainComplex.HomComplex.CohomologyClass.mk zZ = mkClass Z' a ∧
      CochainComplex.HomComplex.CohomologyClass.mk zY = mkClass Y' (cohomologyMap ℤ k g a) ∧
      CochainComplex.HomComplex.Cocycle.equivHomShift.symm zY =
        φA ≫ (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
            (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zZ) ≫
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso (k : ℤ)).hom.app SZ ≫
      (singularCochainSheafPullbackMap ℤ g)⟦(k : ℤ)⟧' := by
  intro F CY CZ SY SZ AY AZ e φA mkClass
  obtain ⟨zZ, hzZ⟩ :=
    homComplex_pullback_cohomologyClass_representative k a
  let hshift : AY ⟶ SY⟦(k : ℤ)⟧ :=
    φA ≫ (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zZ) ≫
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso (k : ℤ)).hom.app SZ ≫
      (singularCochainSheafPullbackMap ℤ g)⟦(k : ℤ)⟧'
  let zY : CochainComplex.HomComplex.Cocycle AY SY (k : ℤ) :=
    CochainComplex.HomComplex.Cocycle.equivHomShift hshift
  have hzY : CochainComplex.HomComplex.CohomologyClass.mk zY =
      mkClass Y' (cohomologyMap ℤ k g a) :=
    homComplex_pullback_homologyClass_naturality g k a zZ hzZ
  refine ⟨zZ, zY, hzZ, hzY, ?_⟩
  change (CochainComplex.HomComplex.Cocycle.equivHomShift).symm
      (CochainComplex.HomComplex.Cocycle.equivHomShift hshift) = hshift
  exact Equiv.symm_apply_apply _ _

end HodgeAtoms.SheafSingular
