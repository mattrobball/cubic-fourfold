module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.GlobalRestriction
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_cochain_pullback_map
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_high_gamma_transport
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_high_pb_gamma_square
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_high_extension_square
@[expose] public section
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular
open scoped Manifold ContDiff
open HodgeAtoms.SheafSingular
namespace HodgeAtoms.SheafSingular

set_option backward.isDefEq.respectTransparency false in
/-- Pullback commutes with the last three stages (extended global sheaf to class). -/
@[blueprint "ext_pullback_high_naturality"]
theorem ext_pullback_high_naturality {Y' Z' : TopCat.{0}} (g : Y' ⟶ Z')
    [(TopCat.Sheaf.pullback AddCommGrpCat.{0} g).Additive] (k : ℤ) :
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
    let P2 : globalSingularCochainSheafComplex ℤ Z' ⟶
        globalSingularCochainSheafComplex ℤ Y' :=
      globalSingularSheafRestriction ℤ g
    let highClass (W : TopCat.{0})
        (y : ((globalSingularCochainSheafComplex ℤ W).extend
          ComplexShape.embeddingUpNat).homology k) :
        CochainComplex.HomComplex.CohomologyClass
          ((CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat.{0} W) 0).obj
            (TopCat.Sheaf.const W (AddCommGrpCat.of ℤ)))
          ((singularCochainSheafComplex ℤ W).extend ComplexShape.embeddingUpNat) k :=
      let FW := TopCat.Sheaf.forget AddCommGrpCat W
      let EW := (evaluation (Opens W)ᵒᵖ AddCommGrpCat).obj (.op ⊤)
      let GW := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor W
      let : FW.Additive := (fun (U : TopCat.{0}) => (inferInstance :
        (TopCat.Sheaf.forget AddCommGrpCat.{0} U).Additive)) W
      let : EW.Additive := by dsimp [EW]; infer_instance
      let : GW.Additive := (fun (U : TopCat.{0}) => (inferInstance :
        (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor U).Additive)) W
      let eComp : FW ⋙ EW ≅ GW := Iso.refl _
      let globalSectionsIso : TopCat.Sheaf.globalSectionsComplexInt W
            ((singularCochainSheafComplex ℤ W).extend ComplexShape.embeddingUpNat) ≅
          (globalSingularCochainSheafComplex ℤ W).extend ComplexShape.embeddingUpNat :=
        HomologicalComplex.mapExtendCanonicalIso GW (singularCochainSheafComplex ℤ W)
            ComplexShape.embeddingUpNat ≪≫
          (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).mapIso
            ((Functor.mapHomologicalComplexCompIso eComp (ComplexShape.up ℕ)).app
              (singularCochainSheafComplex ℤ W)).symm
      let globalSectionsHomology :=
        (HomologicalComplex.homologyMapIso globalSectionsIso k).symm.addCommGroupIsoToAddEquiv
      let homComplexHomology :=
        (HomologicalComplex.homologyMapIso
        (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections W
          ((singularCochainSheafComplex ℤ W).extend ComplexShape.embeddingUpNat))
          k).symm.addCommGroupIsoToAddEquiv
      let homologyClass := CochainComplex.HomComplex.homologyAddEquiv
        ((CochainComplex.singleFunctor (TopCat.Sheaf AddCommGrpCat.{0} W) 0).obj
          (TopCat.Sheaf.const W (AddCommGrpCat.of ℤ)))
        ((singularCochainSheafComplex ℤ W).extend ComplexShape.embeddingUpNat) k
      homologyClass (homComplexHomology (globalSectionsHomology y))
    ∀ (y : ((globalSingularCochainSheafComplex ℤ Z').extend
          ComplexShape.embeddingUpNat).homology k)
      (zZ : CochainComplex.HomComplex.Cocycle AZ SZ k),
      CochainComplex.HomComplex.CohomologyClass.mk zZ = highClass Z' y →
      CochainComplex.HomComplex.CohomologyClass.mk
        (CochainComplex.HomComplex.Cocycle.equivHomShift
          (φA ≫ (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
              (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zZ) ≫
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso k).hom.app SZ ≫
            (singularCochainSheafPullbackMap ℤ g)⟦k⟧')) =
        highClass Y' ((HomologicalComplex.homologyMap
          (HomologicalComplex.extendMap P2 ComplexShape.embeddingUpNat) k).hom y) := by
  intro F CY CZ SY SZ AY AZ e φA P2 highClass y zZ hzZ
  let zF := CochainComplex.HomComplex.Cocycle.equivHomShift
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zZ) ≫
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso k).hom.app SZ)
  -- Express the LHS cohomology class via `precompClass` and `postcompClass`.
  have hLHS_cocycle :
      CochainComplex.HomComplex.Cocycle.equivHomShift
        (φA ≫ (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
            (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zZ) ≫
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso k).hom.app SZ ≫
          (singularCochainSheafPullbackMap ℤ g)⟦k⟧') =
        (zF.postcomp (singularCochainSheafPullbackMap ℤ g)).precomp φA := by
    rw [← Category.assoc ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map _),
      CochainComplex.HomComplex.Cocycle.equivHomShift_comp,
      CochainComplex.HomComplex.Cocycle.equivHomShift_comp_shift]
  rw [hLHS_cocycle]
  -- Move to `homologyAddEquiv.symm`, then `homComplexSingleIntegerIsoGlobalSections`, then `globalSectionsIso`.
  apply (CochainComplex.HomComplex.homologyAddEquiv AY SY k).symm.injective
  have h1 : (CochainComplex.HomComplex.homologyAddEquiv AY SY k).symm
      (CochainComplex.HomComplex.CohomologyClass.mk
        ((zF.postcomp (singularCochainSheafPullbackMap ℤ g)).precomp φA)) =
      HomologicalComplex.homologyMap
        (CochainComplex.HomComplex.postcompMap
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ)
            (singularCochainSheafPullbackMap ℤ g) ≫
          CochainComplex.HomComplex.precompMap φA SY) k
        ((CochainComplex.HomComplex.homologyAddEquiv
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ)
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ) k).symm
          (CochainComplex.HomComplex.CohomologyClass.mk zF)) := by
    apply (CochainComplex.HomComplex.homologyAddEquiv AY SY k).injective
    rw [AddEquiv.apply_symm_apply, HomologicalComplex.homologyMap_comp]
    change _ = CochainComplex.HomComplex.homologyAddEquiv AY SY k
      (HomologicalComplex.homologyMap (CochainComplex.HomComplex.precompMap φA SY) k
        (HomologicalComplex.homologyMap
          (CochainComplex.HomComplex.postcompMap
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ)
            (singularCochainSheafPullbackMap ℤ g)) k _))
    rw [CochainComplex.HomComplex.homologyAddEquiv_precompMap,
      CochainComplex.HomComplex.homologyAddEquiv_postcompMap,
      AddEquiv.apply_symm_apply]
    rfl
  rw [h1]
  -- Apply `homComplexSingleIntegerIsoGlobalSections Y' SY` to both sides.
  apply (HomologicalComplex.homologyMapIso
    (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections Y' SY) k).addCommGroupIsoToAddEquiv.injective
  have h2 := ext_pullback_high_pb_gamma_square Y'
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ)
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ)
    SY φA (singularCochainSheafPullbackMap ℤ g) k
    ((CochainComplex.HomComplex.homologyAddEquiv
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ)
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj SZ) k).symm
      (CochainComplex.HomComplex.CohomologyClass.mk zF))
  have he : e = TopCat.Sheaf.pullbackConstantSheafIso g := by
    let adj := TopCat.Sheaf.pullbackConstantSheafAdj g
    have hAdj : adj.ofNatIsoRight (Iso.refl _) = adj := by
      apply Adjunction.ext
      ext A
      simp [Adjunction.ofNatIsoRight_unit]
    change (adj.ofNatIsoRight (Iso.refl _)).leftAdjointUniq _ = adj.leftAdjointUniq _
    rw [hAdj]
  have h3 := ext_pullback_high_gamma_transport g k zZ
  dsimp only [] at h3
  rw [← he] at h3
  have h4 := ext_pullback_high_extension_square g k
    ((HomologicalComplex.homologyMapIso
        (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections Z' SZ) k).hom
      ((CochainComplex.HomComplex.homologyAddEquiv AZ SZ k).symm
        (CochainComplex.HomComplex.CohomologyClass.mk zZ)))
  -- Define `βY` and extract `βZ (homComplex Z' zZ) = y` from `hzZ`.
  let FWY := TopCat.Sheaf.forget AddCommGrpCat Y'
  let EWY := (evaluation (Opens Y')ᵒᵖ AddCommGrpCat).obj (.op ⊤)
  let GWY := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y'
  let : FWY.Additive := (fun (U : TopCat.{0}) => (inferInstance :
    (TopCat.Sheaf.forget AddCommGrpCat.{0} U).Additive)) Y'
  let : EWY.Additive := by dsimp [EWY]; infer_instance
  let : GWY.Additive := (fun (U : TopCat.{0}) => (inferInstance :
    (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor U).Additive)) Y'
  let βY : TopCat.Sheaf.globalSectionsComplexInt Y' SY ≅
      (globalSingularCochainSheafComplex ℤ Y').extend ComplexShape.embeddingUpNat :=
    HomologicalComplex.mapExtendCanonicalIso GWY (singularCochainSheafComplex ℤ Y')
        ComplexShape.embeddingUpNat ≪≫
      (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).mapIso
        ((Functor.mapHomologicalComplexCompIso (Iso.refl _ : FWY ⋙ EWY ≅ GWY) (ComplexShape.up ℕ)).app
          (singularCochainSheafComplex ℤ Y')).symm
  dsimp only [highClass] at hzZ ⊢
  rw [AddEquiv.symm_apply_apply]
  change (HomologicalComplex.homologyMapIso
      (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections Y' SY) k).hom _ =
    (HomologicalComplex.homologyMapIso
      (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections Y' SY) k).hom
      ((HomologicalComplex.homologyMapIso
        (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections Y' SY) k).inv
        ((HomologicalComplex.homologyMapIso βY k).inv
          (HomologicalComplex.homologyMap
            (HomologicalComplex.extendMap P2 ComplexShape.embeddingUpNat) k y)))
  rw [Iso.inv_hom_id_apply]
  rw [h2, h3]
  -- Apply `globalSectionsIso Y'` to both sides!
  apply (HomologicalComplex.homologyMapIso βY k).addCommGroupIsoToAddEquiv.injective
  change (HomologicalComplex.homologyMapIso βY k).hom _ =
    (HomologicalComplex.homologyMapIso βY k).hom
      ((HomologicalComplex.homologyMapIso βY k).inv
        (HomologicalComplex.homologyMap
          (HomologicalComplex.extendMap P2 ComplexShape.embeddingUpNat) k y))
  rw [Iso.inv_hom_id_apply]
  -- Now LHS is `βY (ΓpbMap (ΓunitMap c)) = βY (ρC c)` = `extendMap P2 (βZ c)` by `h4`!
  let c := (HomologicalComplex.homologyMapIso
      (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections Z' SZ) k).hom
    ((CochainComplex.HomComplex.homologyAddEquiv AZ SZ k).symm
      (CochainComplex.HomComplex.CohomologyClass.mk zZ))
  have hρC :
      HomologicalComplex.homologyMap
          (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y').mapHomologicalComplex
              ℤᵘᵖ).map (singularCochainSheafPullbackMap ℤ g)) k
        (HomologicalComplex.homologyMap
            (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Z').mapHomologicalComplex
                ℤᵘᵖ).map
              (((Adjunction.mapHomologicalComplex (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
                  g)
                (ComplexShape.up ℤ))).unit.app SZ)) k c) =
      HomologicalComplex.homologyMap
          ((((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Z').mapHomologicalComplex
                ℤᵘᵖ).map
              (((Adjunction.mapHomologicalComplex (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
                  g)
                (ComplexShape.up ℤ))).unit.app SZ)) ≫
            (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y').mapHomologicalComplex
                ℤᵘᵖ).map (singularCochainSheafPullbackMap ℤ g))) k c := by
    rw [HomologicalComplex.homologyMap_comp]
    rfl
  change (HomologicalComplex.homologyMapIso βY k).hom
      (HomologicalComplex.homologyMap
          (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y').mapHomologicalComplex
              ℤᵘᵖ).map (singularCochainSheafPullbackMap ℤ g)) k
        (HomologicalComplex.homologyMap
            (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Z').mapHomologicalComplex
                ℤᵘᵖ).map
              (((Adjunction.mapHomologicalComplex (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0}
                  g)
                (ComplexShape.up ℤ))).unit.app SZ)) k c)) = _
  rw [hρC]
  -- Finally show `βZ (homComplex Z' zZ) = y` from `hzZ`!
  let βZ : TopCat.Sheaf.globalSectionsComplexInt Z' SZ ≅
      (globalSingularCochainSheafComplex ℤ Z').extend ComplexShape.embeddingUpNat :=
    HomologicalComplex.mapExtendCanonicalIso
        (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Z')
        (singularCochainSheafComplex ℤ Z') ComplexShape.embeddingUpNat ≪≫
      (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).mapIso
        ((Functor.mapHomologicalComplexCompIso
          (Iso.refl _ : TopCat.Sheaf.forget AddCommGrpCat Z' ⋙
            (evaluation (Opens Z')ᵒᵖ AddCommGrpCat).obj (.op ⊤) ≅
            TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Z')
          (ComplexShape.up ℕ)).app (singularCochainSheafComplex ℤ Z')).symm
  have hy : (HomologicalComplex.homologyMapIso βZ k).hom
      ((HomologicalComplex.homologyMapIso
          (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections Z' SZ) k).hom
        ((CochainComplex.HomComplex.homologyAddEquiv AZ SZ k).symm
          (CochainComplex.HomComplex.CohomologyClass.mk zZ))) = y := by
    rw [hzZ, AddEquiv.symm_apply_apply]
    change (HomologicalComplex.homologyMapIso βZ k).hom
      ((HomologicalComplex.homologyMapIso
          (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections Z' SZ) k).hom
        ((HomologicalComplex.homologyMapIso
            (TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections Z' SZ) k).inv
          ((HomologicalComplex.homologyMapIso βZ k).inv y))) = y
    rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  exact h4.trans (congrArg _ hy)

end HodgeAtoms.SheafSingular
