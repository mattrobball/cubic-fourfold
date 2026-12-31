module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import HodgeAtoms.Nodes.Concepts.structure_sheaf_section_of_ringed_retraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_pullback_site
import HodgeAtoms.Nodes.Concepts.cech_ringed_split_pair.canonical_retraction
import HodgeAtoms.Nodes.Concepts.cech_ringed_split_pair.section_compat
import HodgeAtoms.Nodes.Concepts.cech_ringed_split_pair.base_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)

namespace HodgeAtoms.Stack

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

open SimplicialSpaceEtaleSite (pullbackFunctor topology)

/-- The comparison of direct images along two equal simplicial maps is restriction along a map of
étale objects over the identity of the original object. -/
private theorem exists_eqToIso_ringed_inv_app {W V : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    {m m' : W ⟶ V} (w : m = m') (E : SimplicialSpaceEtaleSite V) :
    ∃ ψ : SimplicialSpaceEtaleSite.pullbackObj m E ⟶ SimplicialSpaceEtaleSite.pullbackObj m' E,
      ψ.hom.right = 𝟙 E.obj.right ∧
      ψ.hom.left.hom ≫ pullback.snd (m'.app E.obj.right).hom E.obj.hom.hom =
        pullback.snd (m.app E.obj.right).hom E.obj.hom.hom ∧
      ∀ G : Sheaf (topology W) (Type (u + 1)),
        ((eqToIso (congrArg (fun m => (Ringed m).geometric.R) w)).inv.app G).hom.app (.op E) =
          G.obj.map ψ.op := by
  subst w
  exact ⟨𝟙 _, rfl, Category.id_comp _, fun G => (G.obj.map_id _).symm⟩

/-- The comparison of a retraction on direct images is restriction along the projections from the
iterated base change. -/
private theorem canonical_beta_inv_app {W U : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (p : W ⟶ U) (d : U ⟶ W)
    (e : RingedToposMorphism.Iso ((Ringed p).comp (Ringed d))
      (RingedToposMorphism.id (SimplicialSpaceEtaleSite.structureSheaf U)))
    (c : pullbackFunctor p ⋙ pullbackFunctor d ≅ 𝟭 _)
    (he : e.toGeometricIso.beta =
      @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _ c (Type (u + 1)) _
        (topology U) (topology W) (topology U)
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d).1 inferInstance ≪≫
      Functor.sheafPushforwardContinuousId _ _)
    (F : Sheaf (topology U) (Type (u + 1))) (E : SimplicialSpaceEtaleSite U) :
    (e.toGeometricIso.beta.inv.app F).hom.app (.op E) = F.obj.map (c.hom.app E).op := by
  rw [he]
  exact Category.id_comp _

/-- The comparison on direct images of the square `p₁ ≫ t = p₂ ≫ t` is restriction along the maps
between the iterated base changes. -/
private theorem square_beta_inv_app {W U V : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (t : U ⟶ V) (p₁ p₂ : W ⟶ U) (ht : p₁ ≫ t = p₂ ≫ t)
    (β : RingedToposMorphism.Iso ((Ringed t).comp (Ringed p₁)) ((Ringed t).comp (Ringed p₂)))
    (hβ : β.toGeometricIso.beta =
      @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (SimplicialSpaceEtaleSite.pullbackFunctorCompIso t p₁) (Type (u + 1)) _
          (topology V) (topology U) (topology W)
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism t).1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p₁).1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (p₁ ≫ t)).1 ≪≫
        eqToIso (congrArg (fun m => (Ringed m).geometric.R) ht) ≪≫
        (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (SimplicialSpaceEtaleSite.pullbackFunctorCompIso t p₂) (Type (u + 1)) _
          (topology V) (topology U) (topology W)
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism t).1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p₂).1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (p₂ ≫ t)).1).symm)
    (E : SimplicialSpaceEtaleSite V)
    (ψ : SimplicialSpaceEtaleSite.pullbackObj (p₁ ≫ t) E ⟶
      SimplicialSpaceEtaleSite.pullbackObj (p₂ ≫ t) E)
    (G : Sheaf (topology W) (Type (u + 1)))
    (hψ : ((eqToIso (congrArg (fun m => (Ringed m).geometric.R) ht)).inv.app G).hom.app (.op E) =
      G.obj.map ψ.op) :
    (β.toGeometricIso.beta.inv.app G).hom.app (.op E) =
      G.obj.map ((SimplicialSpaceEtaleSite.pullbackFunctorCompIso t p₁).hom.app E ≫ ψ ≫
        (SimplicialSpaceEtaleSite.pullbackFunctorCompIso t p₂).inv.app E).op := by
  let a := (SimplicialSpaceEtaleSite.pullbackFunctorCompIso t p₁).hom.app E
  let b := (SimplicialSpaceEtaleSite.pullbackFunctorCompIso t p₂).inv.app E
  have hG : G.obj.map (a ≫ ψ ≫ b).op = (G.obj.map b.op ≫ G.obj.map ψ.op) ≫ G.obj.map a.op :=
    (G.obj.map_comp (ψ ≫ b).op a.op).trans
      (congrArg (fun x => x ≫ G.obj.map a.op) (G.obj.map_comp b.op ψ.op))
  rw [hβ]
  refine Eq.trans ?_ hG.symm
  refine Eq.trans ?_ (congrArg (fun x => (G.obj.map b.op ≫ x) ≫ G.obj.map a.op) hψ)
  rfl

/-- Inverse image for the diagonal of a split pair of atlas maps gives two
sections of the structure map, agreeing on the inverse image of the base. -/
@[blueprint "cech_ringed_split_pair"]
theorem cechRingedSplitPair {W U V : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (t : U ⟶ V) (p₁ p₂ : W ⟶ U) (d : U ⟶ W)
    (hd₁ : d ≫ p₁ = 𝟙 U) (hd₂ : d ≫ p₂ = 𝟙 U) (ht : p₁ ≫ t = p₂ ≫ t) :
    let O := SimplicialSpaceEtaleSite.structureSheaf U
    let r := Ringed d
    let s₁ := Ringed p₁
    let s₂ := Ringed p₂
    let Canonical (p : W ⟶ U)
        (e : RingedToposMorphism.Iso ((Ringed p).comp r) (RingedToposMorphism.id O)) :=
      ∃ c : pullbackFunctor p ⋙ pullbackFunctor d ≅ 𝟭 _,
        (∀ E, (c.hom.app E).hom.right = 𝟙 E.obj.right ∧
          (c.hom.app E).hom.left.hom =
            pullback.snd (d.app E.obj.right).hom ((pullbackFunctor p).obj E).obj.hom.hom ≫
              pullback.snd (p.app E.obj.right).hom E.obj.hom.hom) ∧
        e.toGeometricIso.beta =
          @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _ c (Type (u + 1)) _
            (topology U) (topology W) (topology U)
            (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
            (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d).1 inferInstance ≪≫
          Functor.sheafPushforwardContinuousId _ _
    ∃ (e₁ : RingedToposMorphism.Iso (s₁.comp r) (RingedToposMorphism.id O))
      (e₂ : RingedToposMorphism.Iso (s₂.comp r) (RingedToposMorphism.id O)),
      Canonical p₁ e₁ ∧ Canonical p₂ e₂ ∧
      (Ringed t).structureMap ≫ (structureSheafSectionOfRingedRetraction s₁ r e₁).val =
        (Ringed t).structureMap ≫ (structureSheafSectionOfRingedRetraction s₂ r e₂).val := by
  obtain ⟨c₁, e₁, hc₁, he₁⟩ := exists_ringed_retraction_canonical p₁ d hd₁
  obtain ⟨c₂, e₂, hc₂, he₂⟩ := exists_ringed_retraction_canonical p₂ d hd₂
  obtain ⟨β, hβ⟩ := SimplicialSpaceEtaleSite.ringedToposMorphism_square_iso t p₁ t p₂ ht
  refine ⟨e₁, e₂, ⟨c₁, hc₁, he₁⟩, ⟨c₂, hc₂, he₂⟩, ?_⟩
  refine structureSheafSection_comp_eq_of_directImages (Ringed t) (Ringed d) (Ringed p₁) (Ringed p₂)
    e₁ e₂ β fun F => ?_
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun E => ?_)
  obtain ⟨ψ, hψr, hψl, hψ⟩ := exists_eqToIso_ringed_inv_app ht E.unop
  have h₁ := canonical_beta_inv_app p₁ d e₁ c₁ he₁ F
    (SimplicialSpaceEtaleSite.pullbackObj t E.unop)
  have h₂ := canonical_beta_inv_app p₂ d e₂ c₂ he₂ F
    (SimplicialSpaceEtaleSite.pullbackObj t E.unop)
  have h₃ := square_beta_inv_app t p₁ p₂ ht β hβ E.unop ψ ((Ringed d).geometric.R.obj F) (hψ _)
  have h₄ := pullbackFunctor_split_pair_compat t p₁ p₂ d c₁ c₂ hc₁ hc₂ E.unop ψ hψr hψl
  refine h₁.trans (Eq.trans ?_ (congrArg₂ (fun a b => a ≫ b) h₂ h₃).symm)
  exact (congrArg (fun m => F.obj.map m.op) h₄).trans (F.obj.map_comp _ _)

end HodgeAtoms.Stack
