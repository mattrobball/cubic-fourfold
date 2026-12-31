module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.api
import Mathlib.CategoryTheory.Sites.SheafOfTypes

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

set_option autoImplicit false

universe u

/-- Test compatibility with restriction on a covering family of vertical squares. -/
@[blueprint "chart_sections_glue_square"]
theorem chartSections_glue_square
    {D : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}}
    (B : Sheaf (SimplicialSpaceEtaleSite.topology D) (Type (u + 1)))
    {W : Spaces.AlgSpace.{u}}
    (MW : SheafOfModules.{u + 1} (ringCatSheaf (spRing W)))
    (P : (SimplicialSpaceEtaleSite D)ᵒᵖ ⥤ Type (u + 1))
    (r : ∀ U : SimplicialSpaceEtaleSite D, P.obj (op U) → (U.obj.left ⟶ W))
    (hd : ∀ {U E : SimplicialSpaceEtaleSite D} (p : P.obj (op U)) (d : E ⟶ U),
      d.hom.left ≫ r U p = r E (P.map d.op p))
    (e : ∀ (U : SimplicialSpaceEtaleSite D) (p : P.obj (op U)),
      B.obj.obj (op U) ≃ chartSections ((spModPb (r U p)).obj MW))
    (vertical : ∀ (U E : SimplicialSpaceEtaleSite D), E.obj.right = U.obj.right →
      ∀ (p : P.obj (op U)) (d : E ⟶ U) (y : B.obj.obj (op U)),
      e E (P.map d.op p) (B.obj.map d.op y) = spPull MW d.hom.left (hd p d) (e U p y))
    (U E : SimplicialSpaceEtaleSite D) (p : P.obj (op U)) (d : E ⟶ U)
    (y : B.obj.obj (op U)) (T : Presieve E)
    (hT : Sieve.generate T ∈ SimplicialSpaceEtaleSite.topology D (@IsEtaleSpaceHom) E)
    (loc : ∀ ⦃L : SimplicialSpaceEtaleSite D⦄ (b : L ⟶ E), T b →
      L.obj.right = E.obj.right ∧
        ∃ (G : SimplicialSpaceEtaleSite D) (j : G ⟶ U) (c : L ⟶ G),
          G.obj.right = U.obj.right ∧ b ≫ d = c ≫ j ∧
          ∃ (v : G.obj.left ⟶ W) (z : chartSections ((spModPb v).obj MW)),
            v = r G (P.map j.op p) ∧
            (∀ hj : 𝟙 G.obj.left ≫ v = r G (P.map j.op p),
              e G (P.map j.op p) (B.obj.map j.op y) = spPull MW (𝟙 G.obj.left) hj z) ∧
            (∀ hc : c.hom.left ≫ v = r L (P.map b.op (P.map d.op p)),
              e L (P.map b.op (P.map d.op p)) (B.obj.map b.op (B.obj.map d.op y)) =
                spPull MW c.hom.left hc z)) :
    e E (P.map d.op p) (B.obj.map d.op y) = spPull MW d.hom.left (hd p d) (e U p y) := by
  let pE := P.map d.op p
  let w := spPull MW d.hom.left (hd p d) (e U p y)
  apply (e E pE).eq_symm_apply.mp
  have hs := (isSheaf_iff_isSheaf_of_type _ _).mp B.property
  apply (hs.isSheafFor T hT).isSeparatedFor.ext
  intro L b hb
  obtain ⟨hbdeg, G, j, c, hjdeg, sq, v, z, hv, hj, hc⟩ := loc b hb
  let pL := P.map b.op pE
  let pG := P.map j.op p
  have hsq : b.hom.left ≫ d.hom.left = c.hom.left ≫ j.hom.left :=
    congrArg (fun t : L ⟶ U => t.hom.left) sq
  have ht : (c.hom.left ≫ j.hom.left) ≫ r U p = r L pL :=
    (congrArg (fun t => t ≫ r U p) hsq.symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun t => b.hom.left ≫ t) (hd p d)).trans (hd pE b)))
  have hl : c.hom.left ≫ r G pG = r L pL :=
    (congrArg (fun t => c.hom.left ≫ t) (hd p j).symm).trans
      ((Category.assoc _ _ _).symm.trans ht)
  have htc : c.hom.left ≫ v = r L pL :=
    (congrArg (fun t => c.hom.left ≫ t) hv).trans hl
  have htj : 𝟙 G.obj.left ≫ v = r G pG := (Category.id_comp _).trans hv
  apply (e L pL).injective
  refine (hc htc).trans ?_
  refine (spPull_comp MW c.hom.left (𝟙 G.obj.left) htj hl (Category.comp_id _) htc z).symm.trans ?_
  refine (congrArg (spPull MW c.hom.left hl) ((hj htj).symm.trans (vertical U G hjdeg p j y))).trans ?_
  refine Eq.trans ?_ (vertical E L hbdeg pE b ((e E pE).symm w)).symm
  refine Eq.trans ?_ (congrArg (spPull MW b.hom.left (hd pE b))
    ((e E pE).apply_symm_apply w)).symm
  exact (spPull_comp MW c.hom.left j.hom.left (hd p j) hl rfl ht (e U p y)).trans
    (spPull_comp MW b.hom.left d.hom.left (hd p d) (hd pE b) hsq ht (e U p y)).symm

end HodgeAtoms.Stack
