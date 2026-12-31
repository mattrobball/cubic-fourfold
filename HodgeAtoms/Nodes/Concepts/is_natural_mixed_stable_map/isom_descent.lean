module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import HodgeAtoms.Nodes.«def».stack_layer.separated_dm_isom_scheme_finite
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.torus_rigidity_unramified
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.connected_descent

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- An isomorphism on a geometrically connected fppf cover descends without
any separate compatibility assumption on the double overlap. -/
theorem isomPointwise_descend_of_geometricallyConnected {K : Type u} [Field K]
    {Z : StackOver (Spec (CommRingCat.of K))} (hDM : IsDeligneMumford Z.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    {B X : Scheme.{u}} (a b : StackInGroupoids.Hom (schemeStack B) Z.X)
    (hbase : Z.str ((a.app ⟨op B⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 B))) =
      Z.str ((b.app ⟨op B⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 B))))
    (p : X ⟶ B) [GeometricallyConnected p] [Flat p] [LocallyOfFinitePresentation p]
    (ξ : (StacksBridge.isomPointwise a b).obj (op X)) (hξ : ξ.1 = p) :
    ∃! η : (StacksBridge.isomPointwise a b).obj (op B),
      η.1 = 𝟙 B ∧ (StacksBridge.isomPointwise a b).map p.op η = ξ := by
  obtain ⟨I, q, hfin, e, he⟩ := exists_finite_isomScheme hDM hSep B a b hbase
  have : IsFinite q := hfin
  have : FormallyUnramified q :=
    EquivariantFixedComponentData.formallyUnramified_of_finite_isomPointwise
      (Z := Z) hDM B a b I q e he
  have base {W : Scheme.{u}} (s : W ⟶ I) : (e.hom.app (op W) s).1 = s ≫ q := by
    rw [← StacksBridge.isomPointwiseToBase_app]
    exact congrArg (fun (α : yoneda.obj I ⟶ yoneda.obj B) => α.app (op W) s) he
  have back {W : Scheme.{u}} (t : (StacksBridge.isomPointwise a b).obj (op W)) :
      (show W ⟶ I from e.inv.app (op W) t) ≫ q = t.1 := by
    rw [← base, Iso.inv_hom_id_app_apply]
  let f : X ⟶ I := e.inv.app (op X) ξ
  have hf : f ≫ q = p ≫ 𝟙 B := (back ξ).trans (hξ.trans (Category.comp_id p).symm)
  obtain ⟨g, ⟨hg, hq⟩, uniq⟩ :=
    existsUnique_descend_of_geometricallyConnected p q (𝟙 B) f hf
  refine ⟨e.hom.app (op B) g, ⟨(base g).trans hq, ?_⟩, ?_⟩
  · have hn : e.hom.app (op X) (p ≫ g) =
        (StacksBridge.isomPointwise a b).map p.op (e.hom.app (op B) g) :=
      e.hom.naturality_apply p.op g
    rw [← hn, hg]
    exact Iso.inv_hom_id_app_apply e (op X) ξ
  · intro η hη
    let k : B ⟶ I := e.inv.app (op B) η
    have hk : p ≫ k = f := by
      have hn : e.inv.app (op X) ((StacksBridge.isomPointwise a b).map p.op η) = p ≫ k :=
        e.inv.naturality_apply p.op η
      rw [← hn, hη.2]
    have eq := uniq k ⟨hk, (back η).trans hη.1⟩
    rw [← eq]
    exact (Iso.inv_hom_id_app_apply e (op B) η).symm

end HodgeAtoms.Stack
