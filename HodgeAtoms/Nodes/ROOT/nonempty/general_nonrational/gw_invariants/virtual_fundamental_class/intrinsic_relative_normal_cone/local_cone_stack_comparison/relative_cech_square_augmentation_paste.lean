module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareLocalFactor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareSourceAugmentationCell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composition_inverse_image_compatibility.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square.lift_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_comp_square_iso_paste

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory Opposite SimplicialSpaceEtaleSite
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u w

local notation "SM" => HodgeAtoms.Stack.ofPresheafHom
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option quotPrecheck false in
local notation "sectionMap(" X ", " V ", " P ", " s ")" =>
  ((sheafificationAdjunction (etaleTopology (X).toSchPseudofunctor) (Type _)).homEquiv
    (yoneda.obj V) P).symm (yonedaEquiv.symm s)

set_option backward.isDefEq.respectTransparency false in
/-- Pasting two `relativeCechSquareAugmentationOnRepresentables` comparisons along
composable morphisms of Deligne–Mumford stacks and compatible smooth atlases gives a
comparison satisfying `relativeCechSquareAugmentationOnRepresentables` for the composite. -/
@[blueprint "relative_cech_square_augmentation_paste"]
theorem relativeCechSquareAugmentation_paste
    {X Y Z : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (a : SmoothAtlas X.toSchPseudofunctor)
    (b : SmoothAtlas Y.toSchPseudofunctor)
    (c : SmoothAtlas Z.toSchPseudofunctor)
    {k : b.U ⟶ a.U} {l : c.U ⟶ b.U} {m : c.U ⟶ a.U}
    (e : SM (yoneda.map k) ≫ a.map ≅ b.map ≫ g)
    (f : SM (yoneda.map l) ≫ b.map ≅ c.map ≫ h)
    (d : SM (yoneda.map m) ≫ a.map ≅ c.map ≫ h ≫ g)
    (s : SM (yoneda.map m) ≅ SM (yoneda.map l) ≫ SM (yoneda.map k))
    (hs : d = ((((whiskerRightIso s a.map ≪≫ (α_ _ _ _)) ≪≫
      whiskerLeftIso (SM (yoneda.map l)) e) ≪≫ (α_ _ _ _).symm) ≪≫
        whiskerRightIso f g) ≪≫ (α_ _ _ _)) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idY : Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := 𝟙 _
    let idZ : Z.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdY := stackIdentity_isRepresentable Y
    let hIdZ := stackIdentity_isRepresentable Z
    let cellG : g ≫ idX ≅ idY ≫ g :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
    let cellH : h ≫ idY ≅ idZ ≫ h :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm
    let cellHG : (h ≫ g) ≫ idX ≅ idZ ≫ (h ≫ g) :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (h ≫ g)).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (h ≫ g)).symm
    let p₁ := relativeCechSquareSourceMap hX.isAlgebraicStack hY.isAlgebraicStack
      idX idY hIdX hIdY g g cellG a b k e
    let p₂ := relativeCechSquareSourceMap hY.isAlgebraicStack hZ.isAlgebraicStack
      idY idZ hIdY hIdZ h h cellH b c l f
    let p₁₂ := relativeCechSquareSourceMap hX.isAlgebraicStack hZ.isAlgebraicStack
      idX idZ hIdX hIdZ (h ≫ g) (h ≫ g) cellHG a c m d
    let epsX := relativeCotangentAugmentation hX.isAlgebraicStack idX hIdX a hX
    let epsY := relativeCotangentAugmentation hY.isAlgebraicStack idY hIdY b hY
    let epsZ := relativeCotangentAugmentation hZ.isAlgebraicStack idZ hIdZ c hZ
    let ηG := inducedEtaleRingedToposMorphism g hX hY
    let ηH := inducedEtaleRingedToposMorphism h hY hZ
    let ηHG := inducedEtaleRingedToposMorphism (h ≫ g) hX hZ
    ∀ (hp : p₁₂ = p₂ ≫ p₁)
      (σP : RingedToposMorphism.Iso (Ringed p₁₂) ((Ringed p₁).comp (Ringed p₂)))
      (_hσ : σP.toGeometricIso.beta =
        eqToIso (congrArg (fun r => (Ringed r).geometric.R) hp) ≪≫
          (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
            (pullbackFunctorCompIso p₁ p₂) (Type (u + 1)) _
            (topology _) (topology _) (topology _)
            (pullbackFunctor_isSiteMorphism p₁).1 (pullbackFunctor_isSiteMorphism p₂).1
            (pullbackFunctor_isSiteMorphism (p₂ ≫ p₁)).1).symm)
      {q₁ q₂ q₁₂ : _}
      (v₁ : relativeCechSquareHasPoints hX.isAlgebraicStack hY.isAlgebraicStack
        idX idY hIdX hIdY g g cellG a b k e p₁ q₁)
      (v₂ : relativeCechSquareHasPoints hY.isAlgebraicStack hZ.isAlgebraicStack
        idY idZ hIdY hIdZ h h cellH b c l f p₂ q₂)
      (v₁₂ : relativeCechSquareHasPoints hX.isAlgebraicStack hZ.isAlgebraicStack
        idX idZ hIdX hIdZ (h ≫ g) (h ≫ g) cellHG a c m d p₁₂ q₁₂)
      (e₁ : RingedToposMorphism.Iso (epsX.comp (Ringed p₁)) (ηG.comp epsY))
      (e₂ : RingedToposMorphism.Iso (epsY.comp (Ringed p₂)) (ηH.comp epsZ))
      (e₁₂ : RingedToposMorphism.Iso (epsX.comp (Ringed p₁₂)) (ηHG.comp epsZ)),
      relativeCechSquareAugmentationOnRepresentables hX hY
        hX.isAlgebraicStack hY.isAlgebraicStack idX idY hIdX hIdY g g cellG a b k e v₁ e₁ →
      relativeCechSquareAugmentationOnRepresentables hY hZ
        hY.isAlgebraicStack hZ.isAlgebraicStack idY idZ hIdY hIdZ h h cellH b c l f v₂ e₂ →
      e₁₂.toGeometricIso.alpha =
        Functor.isoWhiskerLeft epsX.geometric.L σP.toGeometricIso.alpha ≪≫
          (Functor.associator epsX.geometric.L (Ringed p₁).geometric.L (Ringed p₂).geometric.L).symm ≪≫
          Functor.isoWhiskerRight e₁.toGeometricIso.alpha (Ringed p₂).geometric.L ≪≫
          Functor.associator ηG.geometric.L epsY.geometric.L (Ringed p₂).geometric.L ≪≫
          Functor.isoWhiskerLeft ηG.geometric.L e₂.toGeometricIso.alpha ≪≫
          (Functor.associator ηG.geometric.L ηH.geometric.L epsZ.geometric.L).symm ≪≫
          Functor.isoWhiskerRight
            (etaleRingedToposCompositionIso g h hX hY hZ).toGeometricIso.alpha.symm
            epsZ.geometric.L →
      relativeCechSquareAugmentationOnRepresentables hX hZ
        hX.isAlgebraicStack hZ.isAlgebraicStack idX idZ hIdX hIdZ (h ≫ g) (h ≫ g) cellHG
        a c m d v₁₂ e₁₂ := by
  intro idX idY idZ hIdX hIdY hIdZ cellG cellH cellHG p₁ p₂ p₁₂ epsX epsY epsZ ηG ηH ηHG
    hp σP hσ q₁ q₂ q₁₂ v₁ v₂ v₁₂ e₁ e₂ e₁₂ hspec₁ hspec₂ hα
  -- Obtain a canonical ePa satisfying relativeCechSquareAugmentationOnRepresentables for (p₁₂, v₁₂)
  obtain ⟨p₀, q₀, v₀, _, ePa₀, hPa₀⟩ :=
    relativeCotangentCechSquare_exists hX hZ hX.isAlgebraicStack hZ.isAlgebraicStack
      idX idZ hIdX hIdZ (h ≫ g) (h ≫ g) cellHG a c m d
  have hpq := relativeCechSquareHasPoints_unique hX.isAlgebraicStack hZ.isAlgebraicStack
    idX idZ hIdX hIdZ (h ≫ g) (h ≫ g) cellHG a c m d v₀ v₁₂
  rcases hpq with ⟨hp₀, hq₀⟩
  subst hp₀; subst hq₀
  have hv₀ : v₀ = v₁₂ := Subsingleton.elim _ _
  subst v₀
  rw [relativeCechSquareAugmentationOnRepresentables_eq,
    relativeCechSquareAugmentationOnRepresentablesGeom_iff] at hspec₁ hspec₂ hPa₀ ⊢
  intro U W r V V' k₁ k' l₁ hl
  obtain ⟨W₁, r₁, Vmid, kmid, lmid, hcover, hfactor⟩ :=
    RelativeDmCotangentPresentationMap.factorCover hX hY g b (pullbackObj p₁ U) U.obj.right rfl V
      (relativeCechSquarePullbackLift hX.isAlgebraicStack hY.isAlgebraicStack
        idX idY hIdX hIdY g g cellG a b k e v₁ U V k₁)
  let U₁ := (SimplicialSpaceEtaleSite.degreeInclusion _ _).obj W₁
  obtain ⟨W₂, r₂, Vlast, klast, llast, hcover₂, hfactor₂⟩ :=
    RelativeDmCotangentPresentationMap.factorCover hY hZ h c (pullbackObj p₂ U₁) U₁.obj.right rfl Vmid
      (relativeCechSquarePullbackLift hY.isAlgebraicStack hZ.isAlgebraicStack
        idY idZ hIdY hIdZ h h cellH b c l f v₂ U₁ Vmid kmid)
  let U₂ := (SimplicialSpaceEtaleSite.degreeInclusion _ _).obj W₂
  have hlocal₁ := hspec₁ U U₁ _ V Vmid k₁ kmid lmid hfactor
  have hlocal₂ := hspec₂ U₁ U₂ _ Vmid Vlast kmid klast llast hfactor₂
  let pg := (Ringed p₁).geometric
  let qg := (Ringed p₂).geometric
  let dg := (Ringed p₁₂).geometric
  let F := ηG.geometric.L
  let G := ηH.geometric.L
  let H := ηHG.geometric.L
  let Q := (presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj V)
  let Q₁ := (presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj Vmid)
  let aMap := sectionMap(Y, Vmid, (sectionPairFunctor g hX hY).obj V, lmid) ≫
    sectionPairsToEtaleInverseImage hX hY g V
  let bMap := sectionMap(Z, Vlast, (sectionPairFunctor h hY hZ).obj Vmid, llast) ≫
    sectionPairsToEtaleInverseImage hY hZ h Vmid
  let pair := etaleCompositeSectionPair g h hX hY hZ V Vmid Vlast lmid llast
  let cMap := sectionMap(Z, Vlast, (sectionPairFunctor (h ≫ g) hX hZ).obj V, pair) ≫
    sectionPairsToEtaleInverseImage hX hZ (h ≫ g) V
  let α := (etaleRingedToposCompositionIso g h hX hY hZ).toGeometricIso.alpha
  have hab : bMap ≫ G.map aMap ≫ α.inv.app Q = cMap := by
    dsimp only [α]
    rw [etaleRingedToposCompositionIso_toGeometricIso_alpha]
    exact etaleCompositionGeometricInverseImageIso_inv_sections g h hX hY hZ
      V Vmid Vlast lmid llast
  let L := epsZ.geometric.L
  let M := epsY.geometric.L
  let Ysh := L.obj (H.obj Q)
  let x := (relativeCechLiftIdentification hX.isAlgebraicStack idX hIdX a hX V).inv.app (op U) k₁
  let y := (relativeCechLiftIdentification hY.isAlgebraicStack idY hIdY b hY Vmid).inv.app (op U₁) kmid
  let z := (relativeCechLiftIdentification hZ.isAlgebraicStack idZ hIdZ c hZ Vlast).inv.app (op U₂) klast
  let i := pullbackFunctorCompIso p₁ p₂ ≪≫ eqToIso (congrArg pullbackFunctor hp.symm)
  let j : U₂ ⟶ pullbackObj p₁₂ U := r₂ ≫ (pullbackFunctor p₂).map r₁ ≫ i.hom.app U
  have hcomp := relativeCechSquarePullbackLift_paste hX hY hZ a b c g h e f d s hs
    v₁ v₂ v₁₂ U W₁ W₂ V Vmid Vlast r₁ r₂ j
    (relativeCechPasteProjection p₁ p₂ p₁₂ hp r₁ r₂)
    k₁ kmid klast lmid llast hfactor hfactor₂
  let mMap := pg.adj.homEquiv (epsX.geometric.L.obj Q) (M.obj (F.obj Q))
    (e₁.toGeometricIso.alpha.hom.app Q)
  let nMap := qg.adj.homEquiv (M.obj Q₁) (L.obj (G.obj Q₁))
    (e₂.toGeometricIso.alpha.hom.app Q₁)
  let tMap := e₂.toGeometricIso.alpha.hom.app (F.obj Q) ≫ L.map (α.inv.app Q)
  let vMap := qg.adj.homEquiv (M.obj (F.obj Q)) Ysh tMap
  let u₀ := dg.adj.homEquiv (epsX.geometric.L.obj Q) Ysh (e₁₂.toGeometricIso.alpha.hom.app Q)
  let u₁ := dg.adj.homEquiv (epsX.geometric.L.obj Q) Ysh (ePa₀.toGeometricIso.alpha.hom.app Q)
  have hm : u₀ ≫ σP.toGeometricIso.beta.hom.app Ysh = mMap ≫ pg.R.map vMap := by
    have hu : e₁₂.toGeometricIso.alpha.hom.app Q =
        σP.toGeometricIso.alpha.hom.app (epsX.geometric.L.obj Q) ≫
          qg.L.map (e₁.toGeometricIso.alpha.hom.app Q) ≫ tMap := by
      rw [hα]
      simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
        Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
        Iso.symm_hom, Functor.associator_hom_app, Functor.associator_inv_app]
      erw [Category.id_comp, Category.id_comp, Category.id_comp]
    dsimp only [u₀]
    rw [hu]
    exact RelativeDmCotangentPresentationMap.transposePaste pg qg dg σP.toGeometricIso
      (e₁.toGeometricIso.alpha.hom.app Q) tMap
  let wMap := G.map aMap ≫ α.inv.app Q
  have hv : M.map aMap ≫ vMap = nMap ≫ qg.R.map (L.map wMap) := by
    have hn : qg.L.map (M.map aMap) ≫ e₂.toGeometricIso.alpha.hom.app (F.obj Q) =
        e₂.toGeometricIso.alpha.hom.app Q₁ ≫ L.map (G.map aMap) :=
      e₂.toGeometricIso.alpha.hom.naturality aMap
    dsimp only [vMap, tMap, nMap, wMap]
    rw [← qg.adj.homEquiv_naturality_left, ← Category.assoc, hn, Category.assoc,
      ← L.map_comp, qg.adj.homEquiv_naturality_right]
    rfl
  have H₁ : (M.obj (F.obj Q)).obj.map r₁.op (mMap.hom.app (op U) x) =
      (M.map aMap).hom.app (op U₁) y := hlocal₁
  have H₂ : (L.obj (G.obj Q₁)).obj.map r₂.op (nMap.hom.app (op U₁) y) =
      (L.map bMap).hom.app (op U₂) z := hlocal₂
  have H₃ : Ysh.obj.map j.op (u₁.hom.app (op U) x) = (L.map cMap).hom.app (op U₂) z :=
    hPa₀ U U₂ j V Vlast k₁ klast pair hcomp
  have H₀ : Ysh.obj.map j.op (u₀.hom.app (op U) x) = (L.map cMap).hom.app (op U₂) z := by
    have h0 : Ysh.obj.map (i.hom.app U).op (u₀.hom.app (op U) x) =
        vMap.hom.app (op (pullbackObj p₁ U)) (mMap.hom.app (op U) x) :=
      (RelativeDmCotangentPresentationMap.sourceBeta_apply p₁ p₂ p₁₂ hp σP hσ Ysh U _).symm.trans
        (congrArg (fun φ => φ.hom.app (op U) x) hm)
    have h1 : (qg.R.obj Ysh).obj.map r₁.op
          (vMap.hom.app (op (pullbackObj p₁ U)) (mMap.hom.app (op U) x)) =
        (L.map wMap).hom.app (op (pullbackObj p₂ U₁)) (nMap.hom.app (op U₁) y) := by
      rw [← vMap.hom.naturality_apply, H₁]
      exact congrArg (fun φ => φ.hom.app (op U₁) y) hv
    have hw : L.map bMap ≫ L.map wMap = L.map cMap :=
      (L.map_comp bMap wMap).symm.trans (congrArg L.map hab)
    have h2 : Ysh.obj.map r₂.op
        ((L.map wMap).hom.app (op (pullbackObj p₂ U₁)) (nMap.hom.app (op U₁) y)) =
        (L.map cMap).hom.app (op U₂) z := by
      dsimp only [Ysh, H, ηHG]
      erw [← (L.map wMap).hom.naturality_apply, H₂]
      exact congrArg (fun φ => φ.hom.app (op U₂) z) hw
    simp only [j, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    exact (congrArg (Ysh.obj.map r₂.op) ((congrArg ((qg.R.obj Ysh).obj.map r₁.op) h0).trans h1)).trans h2
  have he : u₀.hom.app (op U) x = u₁.hom.app (op U) x := by
    apply (Ysh.obj.mapIso (i.app U).op).toEquiv.injective
    apply hcover (qg.R.obj Ysh)
    apply hcover₂ Ysh
    have hboth := H₀.trans H₃.symm
    simp only [j, op_comp, Functor.map_comp, ConcreteCategory.comp_apply] at hboth
    exact hboth
  exact (congrArg (Ysh.obj.map r.op) he).trans (hPa₀ U W r V V' k₁ k' l₁ hl)

end HodgeAtoms.Stack
