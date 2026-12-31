module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.cartesian_projection
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.closed_lift
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.choose_arrow
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_base.api
public noncomputable section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory.Pretriangulated
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open CategoryTheory.Sheaf
open CochainComplex DerivedCategory
attribute [local instance] smallEtaleHasDerivedCategory
set_option cleanup.letToHave false in
/-- A Cartesian lift realizes the descended cotangent comparison with an
arbitrary target presentation, retaining the cone model on the Cartesian lift. -/
theorem coneSpecialization_globalModel {U M S : StackInGroupoids.{0}}
    {p : M.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {q : U.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hU : IsDeligneMumford U) (hP : IsDeligneMumford M) (hS : IsAlgebraicStack S)
    (i : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (hi : HodgeAtoms.Stack.IsClosedImmersion i)
    (cell : i ≫ p ≅ q ≫ 𝟙 S.toSchPseudofunctor)
    (P : RelativeDmCotangentPresentation p)
    (A : RelativeDmCotangentPresentation q) :
    let e := cell ≪≫ (ρ_ q)
    ∃ (B : RelativeDmCotangentPresentation q)
    (Pmap : RelativeDmCotangentPresentationMap P B i (𝟙 _) (e ≪≫ (ρ_ q).symm))
    (hcart : IsTwoCartesian (A := schemeStack B.source.U) (B := U) (C := schemeStack P.source.U)
      (D := M) B.source.map (schemeStackMap Pmap.sourceMap) i P.source.map)
      (hBase : B.base = P.base)
    (_hb : Pmap.baseMap = eqToHom (congrArg SmoothAtlas.U hBase))
    (_he :
    let u₀ : HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 P.base.U)) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_id P.base.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj P.base.U)
    let ep := Bicategory.whiskerRightIso u₀ P.base.map ≪≫ (Bicategory.leftUnitor (a := (schemeStack P.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) P.base.map) ≪≫ (Bicategory.rightUnitor (a := (schemeStack P.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) P.base.map).symm
    HEq Pmap.baseComm ep)
    (X Y : CochainComplex (SheafOfModules.{1}
        (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor))) ℤ)
    (l : X ⟶ Y) (x : Q.obj X ≅ (dmStackDerivedPullback i hP hU).obj (P.cotangentObject hP hS))
    (y : Q.obj Y ≅ B.cotangentObject hU hS),
      Q.map l ≫ y.hom = x.hom ≫ (RelativeDmCotangentDescent hP hU hS hS p q i (𝟙 _)
        (e ≪≫ (ρ_ q).symm) P B).val ∧
      Q.map l ≫ (y ≪≫ dmCotangentIdentitySquareIso hU hS q B A).hom =
        x.hom ≫ (RelativeDmCotangentDescent hP hU hS hS p q i (𝟙 _) cell P A).val ∧
      ∃ π,
        RelativeDmCotangentPresentationMap.ConeModel hU hP hS i hi e P B Pmap hcart l x y π ∧
        Epi ((homologyFunctor _ (-1)).map π) ∧
        Q.map (mappingCone.inr l) ≫ π = y.hom ≫
          (dmDerivedPullbackIdentityIso U hU).inv.app (B.cotangentObject hU hS) ≫
          (RelativeDmCotangentDescent hU hU hS hP.isAlgebraicStack q i (𝟙 _) p
            ((λ_ q) ≪≫ e.symm) B (⟨P.source, B.source, Pmap.sourceMap, Pmap.sourceComm,
              etaleCover_of_closedCartesian i hi P.source.map B.source.map (schemeStackMap Pmap.sourceMap) Pmap.sourceComm hcart⟩ : RelativeDmCotangentPresentation i)).val := by
  intro e
  refine (relativeDmCotangentClosedBaseLift P i hi (e ≪≫ (ρ_ q).symm)).elim fun B z =>
    z.elim fun m z => z.elim fun hBase z => ?_
  have hb := z.1
  have he := z.2.1
  have hcart := z.2.2
  refine (coneSpecialization_chooseArrow
    (RelativeDmCotangentDescent hP hU hS hS p q i (𝟙 _) (e ≪≫ (ρ_ q).symm) P B).val).elim fun X z =>
    z.elim fun Y z => z.elim fun l z => z.elim fun x z => z.elim fun y hl => ?_
  refine ⟨B,m,hcart,hBase,hb,he,X,Y,l,x,y,hl,?_,
    coneSpecialization_cartesianProjection hU hP hS i hi e P B m hcart hBase hb he l x y hl⟩
  have hcell : e ≪≫ (ρ_ q).symm = cell := by
    dsimp only [e]
    simp
  rw [Iso.trans_hom, ← Category.assoc, hl, Category.assoc,
    relativeDmCotangentDescent_comp_identitySquareIso hP hU hS hS p q i (𝟙 _) (e ≪≫ (ρ_ q).symm) P B A, hcell]
end HodgeAtoms.Stack
