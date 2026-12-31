module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.double_split.site_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex_eta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex_eta_square.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.double_split.double_cells
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.double_split.pasted_iso

/-! # Sections of a vertex projection, after base change along a map of diagrams -/

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open SimplicialSpaceEtaleSite

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

variable (G : SemiSimplexCategory ⥤ SemiSimplexCategory) (θ : 𝟭 SemiSimplexCategory ⟶ G)
  {Y E : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (σ : Y ⟶ E)
  (τY : G.op ⋙ Y ⟶ Y) (τE : G.op ⋙ E ⟶ E)
  (hτY : ∀ n, τY.app n = Y.map (θ.app n.unop).op)
  (hτE : ∀ n, τE.app n = E.map (θ.app n.unop).op)
  (w : τY ≫ σ = Functor.whiskerLeft G.op σ ≫ τE)
  (δ : Y ⟶ G.op ⋙ Y) (ν : E ⟶ G.op ⋙ E)
  (c : RingedToposMorphism.Iso ((Ringed σ).comp (simplicialSpaceEtaleSiteReindexRinged G Y))
    ((simplicialSpaceEtaleSiteReindexRinged G E).comp (Ringed (Functor.whiskerLeft G.op σ))))
  (hc : c.toGeometricIso.beta = reindexRingedSquareBeta G σ)
  (g : RingedToposMorphism.Iso ((Ringed (Functor.whiskerLeft G.op σ)).comp (Ringed δ))
    ((Ringed ν).comp (Ringed σ)))
  (hg : IsBaseChangeSquare (Functor.whiskerLeft G.op σ) δ ν σ g)
  (e' : RingedToposMorphism.Iso ((Ringed τY).comp (Ringed δ))
    (RingedToposMorphism.id (SimplicialSpaceEtaleSite.structureSheaf Y)))
  (he' : IsBaseChangeRetraction τY δ e')

include w hc hg he'

/-- Let `δ` and `ν` be common sections of the vertex projections of two diagrams, compatible with
a map `σ`. The induced transformations from the identity to reindexing correspond under `σ`. -/
theorem reindexSection_cell
    (e : RingedToposMorphism.Iso ((Ringed τE).comp (Ringed ν))
      (RingedToposMorphism.id (SimplicialSpaceEtaleSite.structureSheaf E)))
    (he : IsBaseChangeRetraction τE ν e) (X : Sheaf (topology E) (Type (u + 1))) :
    (e'.toGeometricIso.alpha.inv.app ((Ringed σ).geometric.L.obj X) ≫
        (Ringed δ).geometric.L.map ((reindexEtaNatTrans G Y θ τY hτY).app
          ((Ringed σ).geometric.L.obj X))) ≫
      (Ringed δ).geometric.L.map (c.toGeometricIso.alpha.hom.app X) ≫
        g.toGeometricIso.alpha.hom.app
          ((simplicialSpaceEtaleSiteReindexRinged G E).geometric.L.obj X) =
    (Ringed σ).geometric.L.map (e.toGeometricIso.alpha.inv.app X ≫
      (Ringed ν).geometric.L.map ((reindexEtaNatTrans G E θ τE hτE).app X)) := by
  obtain ⟨q, hq⟩ := ringedToposMorphism_square_iso σ τY τE (Functor.whiskerLeft G.op σ) w
  have hq' := isBaseChangeSquare_of_beta σ τY τE (Functor.whiskerLeft G.op σ) w q hq
  have hcell := ringed_retraction_cell σ τY δ τE (Functor.whiskerLeft G.op σ) ν q hq' g hg e he
    e' he' X
  have hsq := reindexEtaNatTrans_square G θ σ τY τE hτY hτE w c hc q hq
  refine (pasted_square_whisker (reindexEtaNatTrans G Y θ τY hτY)
    (reindexEtaNatTrans G E θ τE hτE) c.toGeometricIso.alpha.hom q.toGeometricIso.alpha.hom
    g.toGeometricIso.alpha.hom (fun Z => congrArg (fun z => z.app Z) hsq)
    (e'.toGeometricIso.alpha.inv.app ((Ringed σ).geometric.L.obj X))
    ((Ringed σ).geometric.L.map (e.toGeometricIso.alpha.inv.app X)) ?_).trans
      ((Ringed σ).geometric.L.map_comp _ _).symm
  exact retraction_inv_eq e'.toGeometricIso.alpha e.toGeometricIso.alpha _ _ hcell

/-- Let `δ` be a section of a vertex projection of a diagram, and `ν` a map whose composite with
the vertex projection of a second diagram is the idempotent of a retract `σ`. The transformation
from the identity to reindexing given by `δ` corresponds under `σ` to the one given by `ν`. -/
theorem reindexIdempotent_cell (k : E ⟶ Y)
    (f : RingedToposMorphism.Iso ((Ringed τE).comp (Ringed ν)) ((Ringed σ).comp (Ringed k)))
    (hf : IsBaseChangeSquare τE ν σ k f)
    (s : RingedToposMorphism.Iso ((Ringed k).comp (Ringed σ))
      (RingedToposMorphism.id (SimplicialSpaceEtaleSite.structureSheaf Y)))
    (hs : IsBaseChangeRetraction k σ s) (X : Sheaf (topology E) (Type (u + 1))) :
    (e'.toGeometricIso.alpha.inv.app ((Ringed σ).geometric.L.obj X) ≫
        (Ringed δ).geometric.L.map ((reindexEtaNatTrans G Y θ τY hτY).app
          ((Ringed σ).geometric.L.obj X))) ≫
      (Ringed δ).geometric.L.map (c.toGeometricIso.alpha.hom.app X) ≫
        g.toGeometricIso.alpha.hom.app
          ((simplicialSpaceEtaleSiteReindexRinged G E).geometric.L.obj X) =
    s.toGeometricIso.alpha.inv.app ((Ringed σ).geometric.L.obj X) ≫
      (Ringed σ).geometric.L.map (f.toGeometricIso.alpha.inv.app X ≫
        (Ringed ν).geometric.L.map ((reindexEtaNatTrans G E θ τE hτE).app X)) := by
  obtain ⟨q, hq⟩ := ringedToposMorphism_square_iso σ τY τE (Functor.whiskerLeft G.op σ) w
  have hq' := isBaseChangeSquare_of_beta σ τY τE (Functor.whiskerLeft G.op σ) w q hq
  have hcell := ringed_retraction_cell' σ τY δ τE (Functor.whiskerLeft G.op σ) ν k q hq' g hg f hf
    s hs e' he' X
  have hsq := reindexEtaNatTrans_square G θ σ τY τE hτY hτE w c hc q hq
  refine (pasted_square_whisker (reindexEtaNatTrans G Y θ τY hτY)
    (reindexEtaNatTrans G E θ τE hτE) c.toGeometricIso.alpha.hom q.toGeometricIso.alpha.hom
    g.toGeometricIso.alpha.hom (fun Z => congrArg (fun z => z.app Z) hsq)
    (e'.toGeometricIso.alpha.inv.app ((Ringed σ).geometric.L.obj X))
    (s.toGeometricIso.alpha.inv.app ((Ringed σ).geometric.L.obj X) ≫
      (Ringed σ).geometric.L.map (f.toGeometricIso.alpha.inv.app X)) ?_).trans
      ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ((Ringed σ).geometric.L.map_comp _ _).symm))
  exact idempotent_inv_eq e'.toGeometricIso.alpha s.toGeometricIso.alpha f.toGeometricIso.alpha
    _ _ hcell

end HodgeAtoms.Stack
