module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.points.basic
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- If a presheaf `P` on schemes is isomorphic to the functor of points of a scheme `T` and
the point space of `P` is irreducible, then `T` is irreducible: the evaluation map from the
point space of `P` to `T` is continuous and surjective. -/
@[blueprint "contracted_image.normalization_generic_fibre_scheme.space_scheme.points_irreducible"]
theorem normalizationGenericFibre_space_scheme_points_irreducible (T : Scheme.{u})
    (P : SchemePresheaf.{u}) (e : yoneda.obj T ≅ P)
    (hP : IrreducibleSpace (Points P)) : IrreducibleSpace ↥T := by
  have hfield : ∀ {L : Scheme.{u}}, IsSpecOfField L → Subsingleton L ∧ Nonempty L := by
    intro L hL
    obtain ⟨K, hK, ⟨eK⟩⟩ := hL
    let _ := hK.toField
    let e : L ≅ Spec (CommRingCat.of K) := eK
    refine ⟨⟨fun x y => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e x, ← Scheme.hom_inv_apply e y,
      Subsingleton.elim (e.hom x) (e.hom y)]
  let morOf : ∀ (a : FieldPoint (yoneda.obj T)), a.S ⟶ T := fun a => a.x
  let invFun : Points (yoneda.obj T) → ↥T :=
    Points.lift (fun a => letI := (hfield a.isSpecOfField).2; morOf a (Classical.arbitrary _)) (by
      rintro a b ⟨L, hL, i, j, hij⟩
      obtain ⟨hsub, hne⟩ := hfield hL
      obtain ⟨hsuba, _⟩ := hfield a.isSpecOfField
      obtain ⟨hsubb, _⟩ := hfield b.isSpecOfField
      letI := hne
      letI := hsuba
      letI := hsubb
      have hmor : i ≫ morOf a = j ≫ morOf b :=
        congrArg (fun z : (yoneda.obj T).obj (Opposite.op L) => (z : L ⟶ T)) hij
      calc morOf a (Classical.arbitrary a.S)
          = (i ≫ morOf a) (Classical.arbitrary L) := by
            have h1 : (Classical.arbitrary a.S) = i (Classical.arbitrary L) :=
              Subsingleton.elim _ _
            rw [h1]
            rfl
        _ = (j ≫ morOf b) (Classical.arbitrary L) := by rw [hmor]
        _ = morOf b (Classical.arbitrary b.S) := by
            have h2 : (Classical.arbitrary b.S) = j (Classical.arbitrary L) :=
              Subsingleton.elim _ _
            rw [h2]
            rfl)
  have hleft : Function.LeftInverse invFun (schemePoint T) := by
    intro s
    rw [schemePoint_eq]
    show Points.lift _ _ (Points.mk _) = s
    rw [Points.lift_mk]
    exact Scheme.fromSpecResidueField_apply _ _
  have hform : ∀ (W : Scheme.{u}) (u : yoneda.obj W ⟶ yoneda.obj T) (y : W),
      Points.map u (schemePoint W y) = schemePoint T ((yoneda.preimage u) y) := by
    intro W u y
    conv_lhs => rw [← yoneda.map_preimage u]
    exact schemePoint_map (yoneda.preimage u) y
  have htop : (inferInstance : TopologicalSpace (Points (yoneda.obj T))) =
      TopologicalSpace.coinduced (schemePoint T) inferInstance := by
    show (⨆ (W : Scheme.{u}) (u : yoneda.obj W ⟶ yoneda.obj T),
        TopologicalSpace.coinduced (fun y : W => Points.map u (schemePoint W y))
          inferInstance) = _
    apply le_antisymm
    · apply iSup_le
      intro W
      apply iSup_le
      intro u
      have hfun : (fun y : W => Points.map u (schemePoint W y)) =
          schemePoint T ∘ (yoneda.preimage u) := funext fun y => hform W u y
      rw [hfun]
      exact (coinduced_compose).symm.le.trans
          (coinduced_mono
            (continuous_iff_coinduced_le.mp (yoneda.preimage u).continuous))
    · calc TopologicalSpace.coinduced (schemePoint T) inferInstance
          = TopologicalSpace.coinduced (fun y : T => Points.map (𝟙 _) (schemePoint T y))
              inferInstance := by
            congr 1
            exact (funext fun y => pointsMap_id _ _).symm
        _ ≤ ⨆ u : yoneda.obj T ⟶ yoneda.obj T,
              TopologicalSpace.coinduced (fun y : T => Points.map u (schemePoint T y))
                inferInstance :=
            le_iSup (fun u : yoneda.obj T ⟶ yoneda.obj T =>
              TopologicalSpace.coinduced (fun y : T => Points.map u (schemePoint T y))
                inferInstance) (𝟙 (yoneda.obj T))
        _ ≤ _ := le_iSup (fun W : Scheme.{u} => ⨆ u : yoneda.obj W ⟶ yoneda.obj T,
              TopologicalSpace.coinduced (fun y : W => Points.map u (schemePoint W y))
                inferInstance) T
  have hcontInv : Continuous invFun := by
    have hc : @Continuous _ _ (TopologicalSpace.coinduced (schemePoint T) inferInstance)
        inferInstance invFun :=
      continuous_coinduced_dom.mpr (by
        have hcomp : invFun ∘ schemePoint T = id := funext hleft
        rw [hcomp]
        exact continuous_id)
    rwa [← htop] at hc
  have hsurjMap : Function.Surjective (Points.map e.inv) := by
    intro y
    refine ⟨Points.map e.hom y, ?_⟩
    rw [← pointsMap_comp, e.hom_inv_id, pointsMap_id]
  haveI := hP
  exact Function.Surjective.irreducibleSpace (f := invFun ∘ Points.map e.inv)
    (hcontInv.comp (pointsMap_continuous e.inv)) (hleft.surjective.comp hsurjMap)

end HodgeAtoms.Stack
