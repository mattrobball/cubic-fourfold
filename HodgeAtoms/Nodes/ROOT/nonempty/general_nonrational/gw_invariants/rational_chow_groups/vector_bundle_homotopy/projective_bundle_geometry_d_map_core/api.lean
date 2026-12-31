module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_core
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_core
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_presheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.total_stack_presheaf_base_change_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.total_stack_presheaf_base_change_map
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- On each fibre, the map of total stacks along a fully faithful base and a pointwise injective
map of section presheaves is full. -/
theorem totalStackPresheafBaseChangeMap_app_full
    {Y X : SchPseudofunctor.{u}} (p : Y ⟶ X)
    (G : Y.CoGrothendieckᵒᵖ ⥤ Type u) (F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (α : G ⟶ (Pseudofunctor.CoGrothendieck.map p).op ⋙ F)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (hp : (p.app b).toFunctor.Full)
    (hα : ∀ y, Function.Injective (α.app y)) :
    ((totalStackPresheafBaseChangeMap p G F α).app b).toFunctor.Full := by
  let ιX := Pseudofunctor.CoGrothendieck.ι X b.as.unop
  let ιY := Pseudofunctor.CoGrothendieck.ι Y b.as.unop
  let q := (p.app b).toFunctor
  have hnat {x y : Y.obj b} (f : x ⟶ y) (s : G.obj (op (ιY.obj y))) :
      α.app (op (ιY.obj x)) (G.map (ιY.map f).op s) =
        F.map (ιX.map (q.map f)).op (α.app (op (ιY.obj y)) s) := by
    have h := congrArg (fun k => k s) (α.naturality (ιY.map f).op)
    change α.app _ (G.map (ιY.map f).op s) =
      F.map ((Pseudofunctor.CoGrothendieck.map p).map (ιY.map f)).op (α.app _ s) at h
    have hm : (Pseudofunctor.CoGrothendieck.map p).map (ιY.map f) = ιX.map (q.map f) := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
      change q.map (f ≫ (Y.mapId b).inv.toNatTrans.app y) ≫
          (p.naturality (𝟙 b)).hom.toNatTrans.app y =
        (q.map f ≫ (X.mapId b).inv.toNatTrans.app (q.obj y)) ≫ 𝟙 _
      have hid : (Y.mapId b).inv.toNatTrans.app y ≫ (Y.mapId b).hom.toNatTrans.app y = 𝟙 _ :=
        Cat.Hom.inv_hom_id_toNatTrans_app (Y.mapId b) y
      dsimp only [q]
      rw [Pseudofunctor.StrongTrans.naturality_id_hom_app, Functor.map_comp, Category.assoc,
        ← (p.app b).toFunctor.map_comp_assoc ((Y.mapId b).inv.toNatTrans.app y)
          ((Y.mapId b).hom.toNatTrans.app y), hid]
      erw [(p.app b).toFunctor.map_id, Category.id_comp, Category.comp_id]
    rwa [hm] at h
  refine ⟨fun {x y} k => ?_⟩
  obtain ⟨f, hf⟩ := hp.map_surjective k.base
  have hs : x.fiber.down.as = G.map (ιY.map f).op y.fiber.down.as := by
    apply hα (op (ιY.obj x.base))
    have h : α.app (op (ιY.obj x.base)) x.fiber.down.as =
        F.map (ιX.map k.base).op (α.app (op (ιY.obj y.base)) y.fiber.down.as) :=
      Discrete.eq_of_hom k.fiber
    rw [← hf] at h
    exact h.trans (hnat f y.fiber.down.as).symm
  exact ⟨⟨f, Discrete.eqToHom hs⟩,
    Pseudofunctor.CoGrothendieck.Hom.ext _ _ hf Discrete.hom_eq⟩

/-- On each fibre, the map of total stacks along a faithful base is faithful. -/
theorem totalStackPresheafBaseChangeMap_app_faithful
    {Y X : SchPseudofunctor.{u}} (p : Y ⟶ X)
    (G : Y.CoGrothendieckᵒᵖ ⥤ Type u) (F : X.CoGrothendieckᵒᵖ ⥤ Type u)
    (α : G ⟶ (Pseudofunctor.CoGrothendieck.map p).op ⋙ F)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (hp : (p.app b).toFunctor.Faithful) :
    ((totalStackPresheafBaseChangeMap p G F α).app b).toFunctor.Faithful :=
  ⟨fun {_ _} _ _ h => Pseudofunctor.CoGrothendieck.Hom.ext _ _
    (hp.map_injective (congrArg Pseudofunctor.CoGrothendieck.Hom.base h)) Discrete.hom_eq⟩

/-- On each fibre, a pointwise injective map of section presheaves gives a full functor. -/
theorem totalStackPresheafMap_app_full
    {X : SchPseudofunctor.{u}} {G F : X.CoGrothendieckᵒᵖ ⥤ Type u} (α : G ⟶ F)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (hα : ∀ y, Function.Injective (α.app y)) :
    ((totalStackPresheafMap α).app b).toFunctor.Full := by
  refine ⟨fun {x y} k => ?_⟩
  let ιX := Pseudofunctor.CoGrothendieck.ι X b.as.unop
  let f : x.base ⟶ y.base := k.base
  have hs : x.fiber.down.as = G.map (ιX.map f).op y.fiber.down.as := by
    apply hα (op (ιX.obj x.base))
    have h : α.app (op (ιX.obj x.base)) x.fiber.down.as =
        F.map (ιX.map f).op (α.app (op (ιX.obj y.base)) y.fiber.down.as) :=
      Discrete.eq_of_hom k.fiber
    exact h.trans (congrArg (fun m => m y.fiber.down.as) (α.naturality (ιX.map f).op)).symm
  exact ⟨⟨f, Discrete.eqToHom hs⟩, Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl Discrete.hom_eq⟩

/-- On each fibre, a map of section presheaves gives a faithful functor. -/
theorem totalStackPresheafMap_app_faithful
    {X : SchPseudofunctor.{u}} {G F : X.CoGrothendieckᵒᵖ ⥤ Type u} (α : G ⟶ F)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((totalStackPresheafMap α).app b).toFunctor.Faithful := by
  refine ⟨fun {x y} f g h => ?_⟩
  have h' : (((totalStackPresheafMap α).app b).toFunctor.map f).base =
      (((totalStackPresheafMap α).app b).toFunctor.map g).base := congrArg (fun k => k.base) h
  exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ h' Discrete.hom_eq

section SameBase

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
  (F' : StackFiniteLocallyFreeModule Y.X) {r' : ℕ}
  (hF' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F'.pullback x).rank t = r')
  (iF : F'.carrier ⟶ F.carrier)
  (hEpi : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
    Epi (FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_pullbackHom iF x).op).hom)
  (T : LocallyDiscrete Scheme.{u}ᵒᵖ)

/-- The value of `P(F') ⟶ P(F)` on a point: the same base point, and the section followed by the
map of test bundles. -/
theorem stackProjectiveBundle_sameBaseMapOfDualEpi_app_obj
    (w : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F')
      (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF')).X.toSchPseudofunctor.obj T) :
    (((stackProjectiveBundle_sameBaseMapOfDualEpi Y hY F hF F' hF' iF hEpi).left).app T).toFunctor.obj w =
      ⟨w.base, ULift.up (Discrete.mk ⟨w.fiber.down.as.1 ≫
        stackProjTestSameBaseMap Y hY F hF F' hF' iF hEpi ⟨T.as.unop, w.base⟩,
        (Category.assoc _ _ _).trans ((congrArg (w.fiber.down.as.1 ≫ ·)
          (stackProjTestSameBaseMap_proj Y hY F hF F' hF' iF hEpi ⟨T.as.unop, w.base⟩)).trans
          w.fiber.down.as.2)⟩)⟩ := by
  rfl

/-- `P(F') ⟶ P(F)` is full on each fibre when the maps of test bundles are monomorphisms. -/
theorem stackProjectiveBundle_sameBaseMapOfDualEpi_app_full
    (hmono : ∀ x, Mono (stackProjTestSameBaseMap Y hY F hF F' hF' iF hEpi x)) :
    (((stackProjectiveBundle_sameBaseMapOfDualEpi Y hY F hF F' hF' iF hEpi).left).app T).toFunctor.Full := by
  refine totalStackPresheafMap_app_full _ T fun y s t h => Subtype.ext ?_
  have := hmono y.unop
  exact (cancel_mono (stackProjTestSameBaseMap Y hY F hF F' hF' iF hEpi y.unop)).mp
    (congrArg Subtype.val h)

/-- `P(F') ⟶ P(F)` is faithful on each fibre. -/
theorem stackProjectiveBundle_sameBaseMapOfDualEpi_app_faithful :
    (((stackProjectiveBundle_sameBaseMapOfDualEpi Y hY F hF F' hF' iF hEpi).left).app T).toFunctor.Faithful :=
  totalStackPresheafMap_app_faithful _ T

end SameBase

section BaseChange

variable {S : Scheme.{u}} (Y' Y : StackOver S) (hY' : IsDeligneMumford Y'.X)
  (hY : IsDeligneMumford Y.X) (v : StackOver.Hom Y' Y)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
  (E' : StackFiniteLocallyFreeModule Y'.X) {r' : ℕ}
  (hE' : ∀ (y : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : y.base), (E'.pullback y).rank t = r')
  (φ : E'.carrier ⟶ (stackFiniteLocallyFree_pullback v.left F).carrier)
  (hEpi : ∀ y : Y'.X.toSchPseudofunctor.CoGrothendieck,
    Epi (FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_pullbackHom φ y).op).hom)
  (T : LocallyDiscrete Scheme.{u}ᵒᵖ)

/-- The value of `P(E') ⟶ P(F)` over `v` on a point: the image base point, and the section
followed by the map of test bundles. -/
theorem stackProjectiveBundle_baseChangeMapOfDualEpi_app_obj
    (w : (stackProjectiveBundleStack Y' hY' (stackFiniteLocallyFree_toEtale E')
      (stackFiniteLocallyFree_toEtale_hasRank hY' E' r' hE')).X.toSchPseudofunctor.obj T) :
    (((stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY v F hF E' hE' φ hEpi).left).app T).toFunctor.obj w =
      ⟨(v.left.app T).toFunctor.obj w.base, ULift.up (Discrete.mk ⟨w.fiber.down.as.1 ≫
        stackProjTestBundleMapOfDualEpi Y' Y hY' hY v F hF E' hE' φ hEpi ⟨T.as.unop, w.base⟩,
        (Category.assoc _ _ _).trans ((congrArg (w.fiber.down.as.1 ≫ ·)
          (stackProjTestBundleMapOfDualEpi_proj Y' Y hY' hY v F hF E' hE' φ hEpi
            ⟨T.as.unop, w.base⟩)).trans w.fiber.down.as.2)⟩)⟩ := by
  rfl

/-- `P(E') ⟶ P(F)` is full on each fibre when `v` is and the maps of test bundles are
monomorphisms. -/
theorem stackProjectiveBundle_baseChangeMapOfDualEpi_app_full
    (hv : (v.left.app T).toFunctor.Full)
    (hmono : ∀ y, Mono (stackProjTestBundleMapOfDualEpi Y' Y hY' hY v F hF E' hE' φ hEpi y)) :
    (((stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY v F hF E' hE' φ hEpi).left).app T).toFunctor.Full := by
  refine totalStackPresheafBaseChangeMap_app_full v.left _ _ _ T hv fun y s t h => Subtype.ext ?_
  have := hmono y.unop
  exact (cancel_mono (stackProjTestBundleMapOfDualEpi Y' Y hY' hY v F hF E' hE' φ hEpi y.unop)).mp
    (congrArg Subtype.val h)

/-- `P(E') ⟶ P(F)` is faithful on each fibre when `v` is. -/
theorem stackProjectiveBundle_baseChangeMapOfDualEpi_app_faithful
    (hv : (v.left.app T).toFunctor.Faithful) :
    (((stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY v F hF E' hE' φ hEpi).left).app T).toFunctor.Faithful :=
  totalStackPresheafBaseChangeMap_app_faithful v.left _ _ _ T hv

end BaseChange

end HodgeAtoms.Stack
