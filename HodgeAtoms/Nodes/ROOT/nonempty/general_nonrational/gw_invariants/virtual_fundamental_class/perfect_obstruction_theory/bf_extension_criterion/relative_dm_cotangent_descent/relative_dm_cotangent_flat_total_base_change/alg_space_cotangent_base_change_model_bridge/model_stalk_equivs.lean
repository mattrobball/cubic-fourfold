module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.matched_stalk_equivs
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.FlatEtaleLocalRing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.alg_space_stalk_equiv_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.two_route_fibre_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.model_stalk_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.induced_point_model_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.inverse_image_stalk_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.ringed_topos_cotangent_stalk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import StacksFrontier.AlgebraicGeometry.Topologies.ChangeOfSites.ChosenCoarserSites

/-! # The model local rings of a square of algebraic spaces and its stalk rings -/

public section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)
set_option quotPrecheck false in
local notation "Res(" B ", " S ", " hS ")" =>
  (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).op
set_option quotPrecheck false in
local notation "OO(" X ")" => structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor

/-- The two routes around a commutative square of algebraic spaces send a point to the same
point. -/
theorem vcomp_vcomp_eq_of_comm {U₀ V₀ Z₀ V'₀ : AlgSpace.{u}}
    (d : U₀ ⟶ V₀) (gZ : Z₀ ⟶ V'₀) (pr1 : Z₀ ⟶ U₀) (q : V'₀ ⟶ V₀)
    (hw : pr1 ≫ d = gZ ≫ q) {T : Scheme.{u}}
    (y : StackInGroupoids.Hom (schemeStack T) (ofAlgSpace Z₀)) :
    ((y.vcomp (SpaceMap pr1)).vcomp (SpaceMap d) :
        StackInGroupoids.Hom (schemeStack T) (ofAlgSpace V₀)) =
      (y.vcomp (SpaceMap gZ)).vcomp (SpaceMap q) := by
  have hw' : pr1.hom ≫ d.hom = gZ.hom ≫ q.hom := congrArg (fun k : Z₀ ⟶ V₀ => k.hom) hw
  refine strongTrans_eq_of_pt fun R t => ?_
  exact congrArg (fun k : Z₀.obj ⟶ V₀.obj => k.app (op R)
    (pt Z₀.obj ((y.app ⟨op R⟩).toFunctor.obj t))) hw'

/-- For a commutative square of algebraic spaces and a geometric point `x` of its source, the four
model local rings of a big site at the images of `x` are identified with the four stalk rings of
the cotangent comparison of the square, compatibly with all ring maps. -/
theorem exists_modelStalkEquivs
    {U₀ V₀ Z₀ V'₀ : AlgSpace.{u}}
    (d : U₀ ⟶ V₀) (gZ : Z₀ ⟶ V'₀) (pr1 : Z₀ ⟶ U₀) (q : V'₀ ⟶ V₀)
    (hw : pr1 ≫ d = gZ ≫ q)
    {S₀ : Scheme.{u}} (hterm : IsTerminal S₀)
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hS₀ : B.Contains S₀}
    (hUm : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀ (Res(B, S₀, hS₀) ⋙ U₀.obj))
    (hVm : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀ (Res(B, S₀, hS₀) ⋙ V₀.obj))
    (hZm : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀ (Res(B, S₀, hS₀) ⋙ Z₀.obj))
    (hV'm : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S₀ hS₀ (Res(B, S₀, hS₀) ⋙ V'₀.obj))
    {AU AV AZ AV' : Scheme.{u}}
    (aU : yoneda.obj AU ⟶ U₀.obj) (haU : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aU)
    (hAU : B.Contains AU)
    (aV : yoneda.obj AV ⟶ V₀.obj) (haV : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aV)
    (hAV : B.Contains AV)
    (aZ : yoneda.obj AZ ⟶ Z₀.obj) (haZ : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aZ)
    (hAZ : B.Contains AZ)
    (aV' : yoneda.obj AV' ⟶ V'₀.obj) (haV' : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas aV')
    (hAV' : B.Contains AV')
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology (ofAlgSpace Z₀).toSchPseudofunctor))
    (x : GeometricPoint (ofAlgSpace Z₀)) (e : p.fiber ≅ geometricPointEtaleFiber x.point)
    (hBK : B.Contains (Spec (CommRingCat.of x.K))) :
    let hU₀ := algebraicSpace_isDeligneMumford U₀
    let hV₀ := algebraicSpace_isDeligneMumford V₀
    let hZ₀ := algebraicSpace_isDeligneMumford Z₀
    let hV'₀ := algebraicSpace_isDeligneMumford V'₀
    let dm : (ofAlgSpace U₀).toSchPseudofunctor ⟶ (ofAlgSpace V₀).toSchPseudofunctor := SpaceMap d
    let gZm : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor := SpaceMap gZ
    let pr1m : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ (ofAlgSpace U₀).toSchPseudofunctor := SpaceMap pr1
    let qm : (ofAlgSpace V'₀).toSchPseudofunctor ⟶ (ofAlgSpace V₀).toSchPseudofunctor := SpaceMap q
    let f₁ : (ofAlgSpace Z₀).toSchPseudofunctor ⟶
        (ofAlgSpace V₀).toSchPseudofunctor := pr1m.vcomp dm
    let f₂ : (ofAlgSpace Z₀).toSchPseudofunctor ⟶
        (ofAlgSpace V₀).toSchPseudofunctor := gZm.vcomp qm
    let e₀ : f₁ ≅ f₂ :=
      CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
        (congrArg (fun k : Z₀ ⟶ V₀ => k.hom) hw)
    let rd := inducedEtaleRingedToposMorphism dm hV₀ hU₀
    let rgZ := inducedEtaleRingedToposMorphism gZm hV'₀ hZ₀
    let rpr1 := inducedEtaleRingedToposMorphism pr1m hU₀ hZ₀
    let rq := inducedEtaleRingedToposMorphism qm hV₀ hV'₀
    let s₁ := etaleRingedToposCompositionIso dm pr1m hV₀ hU₀ hZ₀
    let s₂ := etaleRingedToposCompositionIso qm gZm hV₀ hV'₀ hZ₀
    let θ := etaleRingedToposTwoCellIso hV₀ hZ₀ e₀
    let w := modelGeomPoint (hS0 := hS₀) hterm x hBK
    let wU := Stacks.AlgebraicGeometry.Space.geometricPointMap
      (Res(B, S₀, hS₀).whiskerLeft pr1.hom) w
    let wV' := Stacks.AlgebraicGeometry.Space.geometricPointMap
      (Res(B, S₀, hS₀).whiskerLeft gZ.hom) w
    let wVq := Stacks.AlgebraicGeometry.Space.geometricPointMap
      (Res(B, S₀, hS₀).whiskerLeft q.hom) wV'
    let wVd := Stacks.AlgebraicGeometry.Space.geometricPointMap
      (Res(B, S₀, hS₀).whiskerLeft d.hom) wU
    ∀ (δ₁ : Sheaf.RingedToposMorphism.Iso (rd.comp rpr1) (rq.comp rgZ)),
      (∀ A : Sheaf (etaleTopology (ofAlgSpace V₀).toSchPseudofunctor) (Type (u + 1)),
        δ₁.toGeometricIso.alpha.hom.app A =
          s₁.toGeometricIso.alpha.inv.app A ≫
          θ.toGeometricIso.alpha.hom.app A ≫
          s₂.toGeometricIso.alpha.hom.app A) →
      let base := Sheaf.RingedToposMorphism.squareBaseRingMap rd rgZ rq rpr1 δ₁
      ∀ hpt : wVq = wVd,
      ∃ (qU : GrothendieckTopology.Point.{u + 1} (etaleTopology (ofAlgSpace U₀).toSchPseudofunctor))
        (eU : qU.sheafFiber (A := Type (u + 1)) ≅
          rpr1.geometric.L ⋙ p.sheafFiber (A := Type (u + 1)))
        (α : (qU.presheafFiber (A := CommRingCat.{u + 1})).obj
            ((Sheaf.ringedInverseImage rd.geometric).obj OO(V₀)).obj →+*
          (p.presheafFiber (A := CommRingCat.{u + 1})).obj
            ((Sheaf.ringedInverseImage rgZ.geometric).obj OO(V'₀)).obj)
        (β : (qU.presheafFiber (A := CommRingCat.{u + 1})).obj OO(U₀).obj →+*
          (p.presheafFiber (A := CommRingCat.{u + 1})).obj OO(Z₀).obj)
        (_ : ∀ (V : AlgebraicSpaceEtaleObject (ofAlgSpace U₀).toSchPseudofunctor)
          (y : qU.fiber.obj V)
          (r : ((Sheaf.ringedInverseImage rd.geometric).obj OO(V₀)).obj.obj (op V)),
          α ((qU.toPresheafFiber V y ((Sheaf.ringedInverseImage rd.geometric).obj OO(V₀)).obj).hom r) =
            (p.presheafFiberCompIso (forget CommRingCat.{u + 1})).hom.app
              ((Sheaf.ringedInverseImage rgZ.geometric).obj OO(V'₀)).obj
              ((p.sheafFiber (A := Type (u + 1))).map
                (rpr1.geometric.adj.counit.app
                  ((sheafCompose _ (forget CommRingCat.{u + 1})).obj
                    ((Sheaf.ringedInverseImage rgZ.geometric).obj OO(V'₀))))
                (eU.hom.app (rpr1.geometric.R.obj
                    ((sheafCompose _ (forget CommRingCat.{u + 1})).obj
                      ((Sheaf.ringedInverseImage rgZ.geometric).obj OO(V'₀))))
                  (qU.toPresheafFiber V y
                    (rpr1.geometric.R.obj ((sheafCompose _ (forget CommRingCat.{u + 1})).obj
                      ((Sheaf.ringedInverseImage rgZ.geometric).obj OO(V'₀)))).obj
                    (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction rpr1.geometric).homEquiv
                      _ _ base.1).hom.app (op V) r)))))
        (_ : ∀ (V : AlgebraicSpaceEtaleObject (ofAlgSpace U₀).toSchPseudofunctor)
          (y : qU.fiber.obj V) (r : OO(U₀).obj.obj (op V)),
          β ((qU.toPresheafFiber V y OO(U₀).obj).hom r) =
            (p.presheafFiberCompIso (forget CommRingCat.{u + 1})).hom.app OO(Z₀).obj
              ((p.sheafFiber (A := Type (u + 1))).map
                (rpr1.geometric.adj.counit.app
                  ((sheafCompose _ (forget CommRingCat.{u + 1})).obj OO(Z₀)))
                (eU.hom.app (rpr1.geometric.R.obj
                    ((sheafCompose _ (forget CommRingCat.{u + 1})).obj OO(Z₀)))
                  (qU.toPresheafFiber V y
                    (rpr1.geometric.R.obj ((sheafCompose _ (forget CommRingCat.{u + 1})).obj
                      OO(Z₀))).obj
                    (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction rpr1.geometric).homEquiv
                      _ _ rpr1.structureMap).hom.app (op V) r)))))
        (_ : ((p.presheafFiber (A := CommRingCat.{u + 1})).map rgZ.structureMap.hom).hom.comp α =
          β.comp ((qU.presheafFiber (A := CommRingCat.{u + 1})).map rd.structureMap.hom).hom)
        (ρR : Stacks.AlgebraicGeometry.Space.etaleLocalRing B S₀ hS₀ (Res(B, S₀, hS₀) ⋙ V₀.obj) wVq ≃+*
          (qU.presheafFiber (A := CommRingCat.{u + 1})).obj
            ((Sheaf.ringedInverseImage rd.geometric).obj OO(V₀)).obj)
        (ρA : Stacks.AlgebraicGeometry.Space.etaleLocalRing B S₀ hS₀ (Res(B, S₀, hS₀) ⋙ V'₀.obj) wV' ≃+*
          (p.presheafFiber (A := CommRingCat.{u + 1})).obj
            ((Sheaf.ringedInverseImage rgZ.geometric).obj OO(V'₀)).obj)
        (ρB : Stacks.AlgebraicGeometry.Space.etaleLocalRing B S₀ hS₀ (Res(B, S₀, hS₀) ⋙ U₀.obj) wU ≃+*
          (qU.presheafFiber (A := CommRingCat.{u + 1})).obj OO(U₀).obj)
        (ρC : Stacks.AlgebraicGeometry.Space.etaleLocalRing B S₀ hS₀ (Res(B, S₀, hS₀) ⋙ Z₀.obj) w ≃+*
          (p.presheafFiber (A := CommRingCat.{u + 1})).obj OO(Z₀).obj),
        (∀ r, ρA (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap hV'm
            (Res(B, S₀, hS₀).whiskerLeft q.hom) wV' r) = α (ρR r)) ∧
        (∀ r, ρB (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap hUm
            (Res(B, S₀, hS₀).whiskerLeft d.hom) wU
            ((eqToHom (congrArg (Stacks.AlgebraicGeometry.Space.etaleLocalRing B S₀ hS₀
              (Res(B, S₀, hS₀) ⋙ V₀.obj)) hpt)).hom r)) =
          ((qU.presheafFiber (A := CommRingCat.{u + 1})).map rd.structureMap.hom).hom (ρR r)) ∧
        (∀ r, ρC (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap hZm
            (Res(B, S₀, hS₀).whiskerLeft gZ.hom) w r) =
          ((p.presheafFiber (A := CommRingCat.{u + 1})).map rgZ.structureMap.hom).hom (ρA r)) ∧
        (∀ r, ρC (Stacks.AlgebraicGeometry.Space.etaleLocalRingMap hZm
            (Res(B, S₀, hS₀).whiskerLeft pr1.hom) w r) = β (ρB r)) := by
  intro hU₀ hV₀ hZ₀ hV'₀ dm gZm pr1m qm f₁ f₂ e₀ rd rgZ rpr1 rq s₁ s₂ θ w wU wV' wVq wVd
    δ₁ hδ₁ base hpt
  let E := B.toBigEtaleSite
  have hE : ∀ T : Scheme.{u}, B.Contains T → E.Contains T :=
    fun T h => (B.toBigEtaleSite_contains_iff T).mpr h
  let xU : GeometricPoint (ofAlgSpace U₀) := ⟨x.K, x.point.vcomp pr1m⟩
  let xV' : GeometricPoint (ofAlgSpace V'₀) := ⟨x.K, x.point.vcomp gZm⟩
  -- the points, and the model stalk equivalences
  obtain ⟨NZ, aNZ, haNZ, hNZ, -, ηZ, ρC, hρC⟩ :=
    exists_algSpaceStalkEquiv_of_atlas hterm hZm p x e hBK aZ haZ hAZ E hE
  replace hρC := (rhoGermFormula_iff hterm p x e hBK E NZ aNZ ηZ ρC).mpr hρC
  obtain ⟨qU, eU, ιU, eqU, h1U, h3U, mZ⟩ := exists_inducedPoint_with_modelMap pr1 hterm hUm hZm x
    hBK aU haU aZ haZ E hE p e NZ aNZ haNZ hNZ ηZ ρC hρC
  obtain ⟨pV', eG, ιG, eqG, h1G, h3G, mG⟩ := exists_inducedPoint_with_modelMap gZ hterm hV'm hZm x
    hBK aV' haV' aZ haZ E hE p e NZ aNZ haNZ hNZ ηZ ρC hρC
  obtain ⟨NU, aNU, haNU, hNU, -, ηNU, ρB, hρB⟩ :=
    exists_algSpaceStalkEquiv_of_atlas hterm hUm qU xU eqU hBK aU haU hAU E hE
  replace hρB := (rhoGermFormula_iff hterm qU xU eqU hBK E NU aNU ηNU ρB).mpr hρB
  obtain ⟨NG, aNG, haNG, hNG, -, ηG, ρ', hρ'⟩ :=
    exists_algSpaceStalkEquiv_of_atlas hterm hV'm pV' xV' eqG hBK aV' haV' hAV' E hE
  replace hρ' := (rhoGermFormula_iff hterm pV' xV' eqG hBK E NG aNG ηG ρ').mpr hρ'
  obtain ⟨pV, eD, ιD, eqD, h1D, h3D, mD⟩ := exists_inducedPoint_with_modelMap d hterm hVm hUm xU
    hBK aV haV aU haU E hE qU eqU NU aNU haNU hNU ηNU ρB hρB
  obtain ⟨pVq, eQ, ιQ, eqQ, h1Q, h3Q, mQ⟩ := exists_inducedPoint_with_modelMap q hterm hVm hV'm xV'
    hBK aV haV aV' haV' E hE pV' eqG NG aNG haNG hNG ηG ρ' hρ'
  obtain ⟨N1, a1, ha1, hN1, η1, ρ1, hρ1, N2, a2, ha2, hN2, η2, ρ2, hρ2, hmatch⟩ :=
    exists_matched_algSpaceStalkEquivs hterm hVm x.K
      ((x.point.vcomp pr1m).vcomp dm) ((x.point.vcomp gZm).vcomp qm)
      (vcomp_vcomp_eq_of_comm d gZ pr1 q hw x.point) pV pVq eqD eqQ hBK aV haV hAV E hE
  -- the stalk ring maps
  obtain ⟨εR, hεR⟩ := exists_inverseImageStalkEquiv rd.geometric OO(V₀) qU pV eD
  obtain ⟨ε', hε'⟩ := exists_inverseImageStalkEquiv rgZ.geometric OO(V'₀) p pV' eG
  obtain ⟨α, β, hα, hβ, hsq⟩ := exists_alpha_beta_stalkRingMaps rd.structureMap rgZ.structureMap
    rpr1 base.1 base.2 p qU eU
  obtain ⟨-, βq, -, hβq, -⟩ := exists_alpha_beta_stalkRingMaps (𝟙 OO(V₀)) (𝟙 OO(V'₀))
    rq rq.structureMap (by rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])
    pV' pVq eQ
  -- the base: the two routes agree
  have hRA0 := alpha_eps_eq_eps_beta_of_matched_germs rd rgZ rq rpr1 δ₁ p qU pV pV' pVq
    eU eD eG eQ α hα εR hεR ε' hε' βq hβq
    (fun r => ρ1 ((eqToHom (congrArg (Stacks.AlgebraicGeometry.Space.etaleLocalRing
      B S₀ hS₀ (Res(B, S₀, hS₀) ⋙ V₀.obj)) hpt)).hom r)) (fun r => ρ2 r) (fun r => by
        obtain ⟨C, z1, z2, hz, s, hs1, hs2⟩ := hmatch hpt r
        exact ⟨C, _, _, s, hs1, hs2, twoRoutes_germ_atPoint d gZ pr1 q hw p x e
          qU eU ιU eqU h1U h3U pV' eG ιG eqG h1G h3G pV eD ιD eqD h1D h3D pVq eQ ιQ eqQ h1Q h3Q
          δ₁ hδ₁ C z1 z2 hz
          ((sheafCompose (etaleTopology (ofAlgSpace V₀).toSchPseudofunctor)
            (forget CommRingCat.{u + 1})).obj OO(V₀)) s⟩)
  -- the four maps
  exact ⟨qU, eU, α, β, hα, hβ, hsq,
    (eqToIso (congrArg (Stacks.AlgebraicGeometry.Space.etaleLocalRing B S₀ hS₀
      (Res(B, S₀, hS₀) ⋙ V₀.obj)) hpt)).commRingCatIsoToRingEquiv.trans (ρ1.trans εR),
    ρ'.trans ε', ρB, ρC,
    fun r => (congrArg ε' (mQ βq hβq N2 a2 ha2 hN2 η2 ρ2 hρ2 r)).trans (hRA0 r).symm,
    fun r => mD (((qU.presheafFiber (A := CommRingCat.{u + 1})).map rd.structureMap.hom).hom.comp
      εR.toRingHom) (hεR rd.structureMap) N1 a1 ha1 hN1 η1 ρ1 hρ1 _,
    fun r => mG (((p.presheafFiber (A := CommRingCat.{u + 1})).map rgZ.structureMap.hom).hom.comp
      ε'.toRingHom) (hε' rgZ.structureMap) NG aNG haNG hNG ηG ρ' hρ' r,
    fun r => mZ β hβ NU aNU haNU hNU ηNU ρB hρB r⟩

end HodgeAtoms.Stack
