module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change.api
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.PseudonaturalityClosure
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.RightAdjointComparison
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism

/-! # Comparisons of direct images as restrictions along maps of étale objects -/

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open SimplicialSpaceEtaleSite (pullbackFunctor pullbackObj pullbackFunctorCompIso topology)

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- A map of étale objects into a base change is determined by its map of degrees and its
projection to the original object. -/
theorem pullbackObj_hom_ext_snd {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (t : X ⟶ Y)
    (E : SimplicialSpaceEtaleSite Y) {A : SimplicialSpaceEtaleSite X} (f g : A ⟶ pullbackObj t E)
    (hr : f.hom.right = g.hom.right)
    (hl : f.hom.left.hom ≫ pullback.snd (t.app E.obj.right).hom E.obj.hom.hom =
      g.hom.left.hom ≫ pullback.snd (t.app E.obj.right).hom E.obj.hom.hom) : f = g := by
  apply ObjectProperty.hom_ext
  apply CommaMorphism.ext
  · apply ObjectProperty.hom_ext
    apply pullback.hom_ext
    · have hf : f.hom.left.hom ≫ pullback.fst (t.app E.obj.right).hom E.obj.hom.hom =
          A.obj.hom.hom ≫ (X.map f.hom.right).hom :=
        congrArg (fun m => InducedCategory.Hom.hom m) f.hom.w
      have hg : g.hom.left.hom ≫ pullback.fst (t.app E.obj.right).hom E.obj.hom.hom =
          A.obj.hom.hom ≫ (X.map g.hom.right).hom :=
        congrArg (fun m => InducedCategory.Hom.hom m) g.hom.w
      exact hf.trans ((congrArg (fun r => A.obj.hom.hom ≫ (X.map r).hom) hr).trans hg.symm)
    · exact hl
  · exact hr

/-- An isomorphism between the two composites of étale ringed topoi of a square of semisimplicial
spaces is the base change isomorphism if on direct images it is restriction along maps between the
iterated base changes which are compatible with the projections. -/
structure IsBaseChangeSquare {W U U' V : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (t : U ⟶ V) (p : W ⟶ U) (t' : U' ⟶ V) (p' : W ⟶ U')
    (β : RingedToposMorphism.Iso ((Ringed t).comp (Ringed p)) ((Ringed t').comp (Ringed p'))) :
    Prop where
  exists_restriction (E : SimplicialSpaceEtaleSite V) :
    ∃ ψ : pullbackObj p (pullbackObj t E) ⟶ pullbackObj p' (pullbackObj t' E),
      ψ.hom.right = 𝟙 E.obj.right ∧
      ψ.hom.left.hom ≫ pullback.snd (p'.app E.obj.right).hom (pullbackObj t' E).obj.hom.hom ≫
          pullback.snd (t'.app E.obj.right).hom E.obj.hom.hom =
        pullback.snd (p.app E.obj.right).hom (pullbackObj t E).obj.hom.hom ≫
          pullback.snd (t.app E.obj.right).hom E.obj.hom.hom ∧
      ∀ G : Sheaf (topology W) (Type (u + 1)),
        (β.toGeometricIso.beta.inv.app G).hom.app (op E) = G.obj.map ψ.op

/-- An isomorphism from the composite of étale ringed topoi of a map of semisimplicial spaces and
a section of it to the identity is the base change isomorphism if on direct images it is
restriction along the projections from the iterated base changes. -/
structure IsBaseChangeRetraction {W U : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (p : W ⟶ U) (d : U ⟶ W)
    (e : RingedToposMorphism.Iso ((Ringed p).comp (Ringed d))
      (RingedToposMorphism.id (SimplicialSpaceEtaleSite.structureSheaf U))) : Prop where
  exists_restriction (E : SimplicialSpaceEtaleSite U) :
    ∃ c : pullbackObj d (pullbackObj p E) ⟶ E,
      c.hom.right = 𝟙 E.obj.right ∧
      c.hom.left.hom =
        pullback.snd (d.app E.obj.right).hom (pullbackObj p E).obj.hom.hom ≫
          pullback.snd (p.app E.obj.right).hom E.obj.hom.hom ∧
      ∀ F : Sheaf (topology U) (Type (u + 1)),
        (e.toGeometricIso.beta.inv.app F).hom.app (op E) = F.obj.map c.op

/-- The comparison of direct images of a commutative square of semisimplicial spaces is
restriction along maps of étale objects compatible with the projections. -/
theorem isBaseChangeSquare_of_beta {W U U' V : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (t : U ⟶ V) (p : W ⟶ U) (t' : U' ⟶ V) (p' : W ⟶ U') (ht : p ≫ t = p' ≫ t')
    (β : RingedToposMorphism.Iso ((Ringed t).comp (Ringed p)) ((Ringed t').comp (Ringed p')))
    (hβ : β.toGeometricIso.beta =
      @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (pullbackFunctorCompIso t p) (Type (u + 1)) _
          (topology V) (topology U) (topology W)
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism t).1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (p ≫ t)).1 ≪≫
        eqToIso (congrArg (fun m => (Ringed m).geometric.R) ht) ≪≫
        (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (pullbackFunctorCompIso t' p') (Type (u + 1)) _
          (topology V) (topology U') (topology W)
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism t').1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p').1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (p' ≫ t')).1).symm) :
    IsBaseChangeSquare t p t' p' β := by
  refine ⟨fun E => ?_⟩
  have hψ : ∃ ψ : pullbackObj (p ≫ t) E ⟶ pullbackObj (p' ≫ t') E,
      ψ.hom.right = 𝟙 E.obj.right ∧
      ψ.hom.left.hom ≫ pullback.snd ((p' ≫ t').app E.obj.right).hom E.obj.hom.hom =
        pullback.snd ((p ≫ t).app E.obj.right).hom E.obj.hom.hom ∧
      ∀ G : Sheaf (topology W) (Type (u + 1)),
        ((eqToIso (congrArg (fun m => (Ringed m).geometric.R) ht)).inv.app G).hom.app (op E) =
          G.obj.map ψ.op := by
    clear hβ
    generalize p' ≫ t' = m at ht
    subst ht
    exact ⟨𝟙 _, rfl, Category.id_comp _, fun G => (G.obj.map_id _).symm⟩
  obtain ⟨ψ, hr, hl, hG⟩ := hψ
  let a := (pullbackFunctorCompIso t p).hom.app E
  let b := (pullbackFunctorCompIso t' p').inv.app E
  have ha : a = (SimplicialSpaceEtaleSite.pullbackCompIsoApp t p E).hom :=
    congrArg Iso.hom (CategoryTheory.Iso.ext_inv
      (α := (pullbackFunctorCompIso t p).app E)
      (β := SimplicialSpaceEtaleSite.pullbackCompIsoApp t p E)
      (SimplicialSpaceEtaleSite.pullbackFunctorCompIso_inv_app t p E))
  have hb : b = (SimplicialSpaceEtaleSite.pullbackCompIsoApp t' p' E).inv :=
    SimplicialSpaceEtaleSite.pullbackFunctorCompIso_inv_app t' p' E
  have har : a.hom.right = 𝟙 E.obj.right := by rw [ha]; rfl
  have hbr : b.hom.right = 𝟙 E.obj.right := by rw [hb]; rfl
  have hal : a.hom.left.hom ≫ pullback.snd ((p ≫ t).app E.obj.right).hom E.obj.hom.hom =
      pullback.snd (p.app E.obj.right).hom (pullbackObj t E).obj.hom.hom ≫
        pullback.snd (t.app E.obj.right).hom E.obj.hom.hom := by
    rw [ha]; exact pullbackRightPullbackFstIso_hom_snd _ _ _
  have hbl : b.hom.left.hom ≫
      pullback.snd (p'.app E.obj.right).hom (pullbackObj t' E).obj.hom.hom ≫
        pullback.snd (t'.app E.obj.right).hom E.obj.hom.hom =
      pullback.snd ((p' ≫ t').app E.obj.right).hom E.obj.hom.hom := by
    rw [hb]; exact pullbackRightPullbackFstIso_inv_snd_snd _ _ _
  refine ⟨a ≫ ψ ≫ b, ?_, ?_, fun G => ?_⟩
  · change a.hom.right ≫ ψ.hom.right ≫ b.hom.right = _
    rw [har, hr, hbr]
    exact (Category.id_comp _).trans (Category.id_comp _)
  · change (a.hom.left.hom ≫ ψ.hom.left.hom ≫ b.hom.left.hom) ≫ _ = _
    refine (Category.assoc _ _ _).trans ((congrArg (a.hom.left.hom ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (ψ.hom.left.hom ≫ ·) hbl).trans hl))).trans hal)
  · have hGm : G.obj.map (a ≫ ψ ≫ b).op = (G.obj.map b.op ≫ G.obj.map ψ.op) ≫ G.obj.map a.op :=
      (G.obj.map_comp (ψ ≫ b).op a.op).trans
        (congrArg (fun x => x ≫ G.obj.map a.op) (G.obj.map_comp b.op ψ.op))
    rw [hβ]
    refine Eq.trans ?_ hGm.symm
    refine Eq.trans ?_ (congrArg (fun x => (G.obj.map b.op ≫ x) ≫ G.obj.map a.op) (hG G))
    rfl

/-- The comparison of direct images of a retraction is restriction along the projection from the
iterated base change. -/
theorem isBaseChangeRetraction_of_beta {W U : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (p : W ⟶ U) (d : U ⟶ W)
    (e : RingedToposMorphism.Iso ((Ringed p).comp (Ringed d))
      (RingedToposMorphism.id (SimplicialSpaceEtaleSite.structureSheaf U)))
    (c : pullbackFunctor p ⋙ pullbackFunctor d ≅ 𝟭 _)
    (hc : ∀ E, (c.hom.app E).hom.right = 𝟙 E.obj.right ∧
      (c.hom.app E).hom.left.hom =
        pullback.snd (d.app E.obj.right).hom ((pullbackFunctor p).obj E).obj.hom.hom ≫
          pullback.snd (p.app E.obj.right).hom E.obj.hom.hom)
    (he : e.toGeometricIso.beta =
      @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _ c (Type (u + 1)) _
        (topology U) (topology W) (topology U)
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d).1 inferInstance ≪≫
      Functor.sheafPushforwardContinuousId _ _) :
    IsBaseChangeRetraction p d e := by
  refine ⟨fun E => ⟨c.hom.app E, (hc E).1, (hc E).2, fun F => ?_⟩⟩
  rw [he]
  exact Category.id_comp _

end HodgeAtoms.Stack
