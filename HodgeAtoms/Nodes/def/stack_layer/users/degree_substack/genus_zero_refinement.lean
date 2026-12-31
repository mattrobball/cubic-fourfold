module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import HodgeAtoms.Nodes.def.stack_layer.marked_map_groupoids
import HodgeAtoms.Nodes.def.stack_layer.users.degree_substack.genus_zero_curve_property_refinement
import HodgeAtoms.Nodes.def.stack_layer.users.degree_substack.genus_zero_curve_object_refinement

/-! # Genus saturation over a finitely generated subalgebra -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace HodgeAtoms.Stack

universe u

/-- Genus saturation: a prestable map `F` over `Spec B` (`B` finitely generated) whose pullback to
`Spec A` is isomorphic, over `Spec A`, to a genus-zero marked-map object `ηA` already saturates:
over some finitely generated `B' ≥ B` it is isomorphic to a genus-zero marked-map object `ηB`. -/
@[blueprint "def.stack_layer.users.degree_substack.genus_zero_refinement"]
theorem genus_zero_refinement
    (R : Type u) [CommRing R]
    (Y : Scheme.{u}) (sY : Y ⟶ Spec (.of R))
    [IsIntegral Y] [ConnectedSpace Y] [Smooth sY] [IsGrothendieckProjective sY]
    (n : ℕ) (A : Type u) [CommRing A] [Algebra R A]
    (B : Subalgebra R A) (hB : B.FG)
    (F : TauCeti.AlgebraicGeometry.PrestableMap
      (pullback.snd sY (Spec.map (CommRingCat.ofHom (algebraMap R B)))) n)
    (hflatF : Flat F.curve.toBase)
    (hlfpF : LocallyOfFinitePresentation F.curve.toBase)
    (φB : Spec (.of A) ⟶ Spec (.of B))
    (hφB : φB = Spec.map (CommRingCat.ofHom B.val.toRingHom))
    (ηA : MarkedMapObject sY (Spec.map (CommRingCat.ofHom (algebraMap R A))) n)
    (eA : pullback F.curve.toBase φB ≅ ηA.of.obj.curve.total)
    (heA : eA.hom ≫ ηA.of.obj.curve.toBase = pullback.snd F.curve.toBase φB) :
    ∃ B' : Subalgebra R A,
      ∃ hB' : B'.FG,
        ∃ hBB' : B ≤ B',
          let ν : Spec (.of B') ⟶ Spec (.of B) :=
            Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hBB'))
          ∃ φ' : Spec (.of A) ⟶ Spec (.of B'),
            φ' = Spec.map (CommRingCat.ofHom B'.val.toRingHom) ∧ φ' ≫ ν = φB ∧
            ∃ ηB : MarkedMapObject sY (Spec.map (CommRingCat.ofHom (algebraMap R B'))) n,
              ∃ iB : pullback F.curve.toBase ν ≅ ηB.of.obj.curve.total,
                iB.hom ≫ ηB.of.obj.curve.toBase = pullback.snd F.curve.toBase ν ∧
                (∀ i, ∃ x : Spec (.of B') ⟶ pullback F.curve.toBase ν,
                  x ≫ pullback.fst F.curve.toBase ν = ν ≫ F.curve.marking i ∧
                  x ≫ pullback.snd F.curve.toBase ν = 𝟙 _ ∧
                  x ≫ iB.hom = ηB.of.obj.curve.marking i) ∧
                iB.hom ≫ (ηB.of.obj.map ≫ pullback.fst sY
                    (Spec.map (CommRingCat.ofHom (algebraMap R B')))) =
                  (pullback.fst F.curve.toBase ν ≫ F.map) ≫ pullback.fst sY
                    (Spec.map (CommRingCat.ofHom (algebraMap R B))) := by
  obtain ⟨B', hB', hBB', hgenus⟩ :=
    genus_zero_curve_property_refinement R Y sY n A B hB F hflatF hlfpF φB hφB ηA eA heA
  refine ⟨B', hB', hBB', ?_⟩
  let ν : Spec (.of B') ⟶ Spec (.of B) :=
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hBB'))
  exact genus_zero_curve_object_refinement R Y sY n A B hB F hflatF hlfpF φB hφB
    B' hB' hBB' ν rfl hgenus

end HodgeAtoms.Stack
