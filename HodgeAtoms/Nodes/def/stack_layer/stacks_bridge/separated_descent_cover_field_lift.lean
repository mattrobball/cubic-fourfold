module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import Mathlib.AlgebraicGeometry.Pullbacks

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- A field-valued point of a scheme `V` lifts, after a field extension, to any scheme `W` over
`V` having a point over its underlying point: take the residue field at a point of the fibre
product of the field spectrum with `W` lying over the two given points. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent_cover.field_lift"]
theorem exists_fieldPoint_lift {V W K : Scheme.{u}} {a : W ⟶ V}
    (hK : IsSpecOfField K) (v : K ⟶ V) (w0 : W) (hw0 : ∃ pt : K, a w0 = v pt) :
    ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ K) (w : L ⟶ W), w ≫ a = i ≫ v := by
  obtain ⟨ptK, hptK⟩ := hw0
  obtain ⟨z, hz1, hz2⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := v) (g := a) ptK w0 hptK.symm
  refine ⟨Spec ((pullback v a).residueField z),
    ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩,
    (pullback v a).fromSpecResidueField z ≫ pullback.fst v a,
    (pullback v a).fromSpecResidueField z ≫ pullback.snd v a, ?_⟩
  calc ((pullback v a).fromSpecResidueField z ≫ pullback.snd v a) ≫ a
      = (pullback v a).fromSpecResidueField z ≫ (pullback.snd v a ≫ a) := by
        rw [Category.assoc]
    _ = (pullback v a).fromSpecResidueField z ≫ (pullback.fst v a ≫ v) := by
        rw [pullback.condition]
    _ = ((pullback v a).fromSpecResidueField z ≫ pullback.fst v a) ≫ v := by
        rw [Category.assoc]

end HodgeAtoms.Stack
