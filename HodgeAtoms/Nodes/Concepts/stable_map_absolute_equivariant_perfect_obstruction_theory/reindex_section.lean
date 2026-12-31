module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.identity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex_eta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_eta_point_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.ringedEtaCompat

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms.Stack
open SimplicialSpaceEtaleSite
universe u
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

universe w

set_option backward.isDefEq.respectTransparency false in
theorem ringedEtaCompat_retraction {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (p t : RingedToposMorphism R S) (δ : RingedToposMorphism S R)
    (e : RingedToposMorphism.Iso (p.comp δ) (RingedToposMorphism.id R))
    (a : p.geometric.L ⟶ t.geometric.L)
    (ha : (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction t.geometric).homEquiv R S
          t.structureMap) ≫
      (conjugateEquiv t.geometric.adj p.geometric.adj a).app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction p.geometric).homEquiv R S
          p.structureMap)) :
    let I := RingedToposMorphism.id R
    let T := t.comp δ
    let η : I.geometric.L ⟶ T.geometric.L := e.toGeometricIso.alpha.inv ≫
      Functor.whiskerRight a δ.geometric.L
    (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction T.geometric).homEquiv R R
          T.structureMap) ≫
      (conjugateEquiv T.geometric.adj I.geometric.adj η).app
        ((sheafCompose J (forget CommRingCat.{w})).obj R) =
      (sheafCompose J (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction I.geometric).homEquiv R R
          I.structureMap) := by
  exact ringedEtaCompat_comp (f := RingedToposMorphism.id R) (g := p.comp δ)
    (h := t.comp δ) e.toGeometricIso.alpha.inv (Functor.whiskerRight a δ.geometric.L)
    (ringedEtaCompat_iso_inv e) (ringedEtaCompat_whiskerRight p t δ a ha)

set_option backward.isDefEq.respectTransparency true in
theorem reindexSectionEta (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    (Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (θ : 𝟭 SemiSimplexCategory ⟶ G) (p : G.op ⋙ Y ⟶ Y)
    (hp : ∀ n, p.app n = Y.map (θ.app n.unop).op)
    (δ : Y ⟶ G.op ⋙ Y)
    (e : RingedToposMorphism.Iso ((Ringed p).comp (Ringed δ))
      (RingedToposMorphism.id (SimplicialSpaceEtaleSite.structureSheaf Y))) :
    let R := SimplicialSpaceEtaleSite.structureSheaf Y
    let I := RingedToposMorphism.id R
    let t := (simplicialSpaceEtaleSiteReindexRinged G Y).comp (Ringed δ)
    let η : I.geometric.L ⟶ t.geometric.L := e.toGeometricIso.alpha.inv ≫
      Functor.whiskerRight (reindexEtaNatTrans G Y θ p hp) (Ringed δ).geometric.L
    (sheafCompose (topology Y) (forget CommRingCat.{u+1})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction t.geometric).homEquiv R R
          t.structureMap) ≫
      (conjugateEquiv t.geometric.adj I.geometric.adj η).app
        ((sheafCompose (topology Y) (forget CommRingCat.{u+1})).obj R) =
      (sheafCompose (topology Y) (forget CommRingCat.{u+1})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction I.geometric).homEquiv R R
          I.structureMap) := by
  exact ringedEtaCompat_retraction (Ringed p) (simplicialSpaceEtaleSiteReindexRinged G Y)
    (Ringed δ) e (reindexEtaNatTrans G Y θ p hp) (reindexEtaNatTrans_ringCompat G Y θ p hp)

end HodgeAtoms.Stack
