module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.torus_trivial_action
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.weight_detection
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1

open scoped Classical in
/-- If orthogonal idempotents, after a functor, turn `α` into the maps `m i`, and equality of maps
is detected by these idempotents after a faithful functor, then `α` commutes with their images. -/
theorem map_comm_of_idempotent_detection {C D E J : Type*} [Category* C] [Preadditive C]
    [Category* D] [Preadditive D] [Category* E] (L : C ⥤ D) [L.Additive] (F : D ⥤ E) [F.Faithful]
    {H : C} (e : J → (H ⟶ H)) (ho : ∀ i k, e i ≫ e k = if i = k then e i else 0)
    (α : L.obj H ⟶ L.obj H) (m : J → (L.obj H ⟶ L.obj H))
    (h1 : ∀ i, α ≫ L.map (e i) = L.map (e i) ≫ m i)
    (h2 : ∀ f g : F.obj (L.obj H) ⟶ F.obj (L.obj H),
      (∀ i, f ≫ F.map (L.map (e i)) = g ≫ F.map (L.map (e i))) → f = g) (χ : J) :
    L.map (e χ) ≫ α = α ≫ L.map (e χ) := by
  apply F.map_injective
  refine h2 _ _ fun i => ?_
  rw [← F.map_comp, ← F.map_comp]
  refine congrArg F.map ?_
  have h3 : L.map (e χ) ≫ L.map (e i) = if χ = i then L.map (e χ) else 0 := by
    rw [← L.map_comp, ho]
    split
    · rfl
    · exact L.map_zero _ _
  rw [Category.assoc, Category.assoc, h1 i, reassoc_of% h3, h3]
  by_cases h : χ = i
  · subst h
    rw [ite_eq_left rfl]
    exact (h1 χ).symm
  · rw [ite_eq_right h, zero_comp, comp_zero]

/-- For the trivial action of a split torus, each weight projector of a linearized quasi-coherent
module is equivariant for the linearization. -/
theorem moduleWeightProjector_isEquivariant {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let hTY := groupSchemeActionProduct_isDeligneMumford T YOver hY
    let hTTY := groupSchemeActionTriple_isDeligneMumford T YOver hY
    let RY := structureSheafCommRing YOver.X.toSchPseudofunctor
    let act := trivialDmStackGroupAction T Y
    ∀ (H : DifferentialStackModules YOver.X)
      (hH : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) H)
      (lin : DmStackModuleLinearization S T.X hY act hTY hTTY H)
      (χ : TauCeti.SplitTorus.characterGroup (Fin r)),
      IsEquivariantModuleHom r Y hY lin lin (moduleWeightProjector r Y hY H hH lin χ) := by
  classical
  intro T YOver hTY hTTY RY act H hH lin χ
  let Z : StackOver S := ⟨YOver.X, YOver.toBase⟩
  let p := groupSchemeActionProjectionPseudofunctor T.X Z
  have hs : act.smul = p := trivialDmStackGroupAction_smul_eq_proj T Y
  let L := dmModulePullback p hY hTY
  let e := fun ψ => moduleWeightProjector r Y hY H hH lin ψ
  let c := dmModulePullbackCongr hY hTY hs
  let α : L.obj H ≅ L.obj H := lin.lin ≪≫ c.app H
  have ho : ∀ i k, e i ≫ e k = if i = k then e i else 0 := by
    intro i k
    refine (moduleWeightProjector_comp r Y hY H hH lin i k).trans ?_
    by_cases h : i = k
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  obtain ⟨h1, h2⟩ := splitTorus_weight_detection r Z hY H hH e ho α
    (fun i => moduleWeightProjector_def r Y hY H hH lin i)
  have : L.Additive := dmModulePullback_additive p hY hTY
  have hf : (dmModulePullback (Pseudofunctor.StrongTrans.id
      (groupSchemeActionProduct T.X Z).X.toSchPseudofunctor) hTY hTY).Faithful :=
    Functor.Faithful.of_iso (dmModulePullbackId hTY).symm
  have hc : L.map (e χ) ≫ α.hom = α.hom ≫ L.map (e χ) :=
    map_comm_of_idempotent_detection L (dmModulePullback (Pseudofunctor.StrongTrans.id
      (groupSchemeActionProduct T.X Z).X.toSchPseudofunctor) hTY hTY) e ho α.hom _ h1 (h2 hTY _) χ
  have hn : (dmModulePullback act.smul hY hTY).map (e χ) ≫ c.hom.app H =
      c.hom.app H ≫ L.map (e χ) := c.hom.naturality (e χ)
  refine (isEquivariantModuleHom_iff r Y hY lin lin (e χ)).mpr ?_
  apply (cancel_mono (c.hom.app H)).mp
  refine (Category.assoc _ _ _).trans (hc.trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (lin.lin.hom ≫ ·) hn.symm

end HodgeAtoms
