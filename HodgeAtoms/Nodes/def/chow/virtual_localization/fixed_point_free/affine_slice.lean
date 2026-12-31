module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Groupoids.Slicing.MaxSliceQuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Morphisms.Finite.TargetLocal
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.DimensionFormula
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.FiniteOverDenseOpen
import StacksFrontier.AlgebraicGeometry.Etale.DescentEffectivity.ChartShrinkFlat

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Groupoids

namespace HodgeAtoms.Stack

universe u

/-- An affine slice whose arrows cover a nonempty open finitely. -/
theorem exists_affine_slice_finite_over_nonempty_open {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsNoetherian G.objects.left] [IsNoetherian G.arrows.left]
    [Smooth G.source.left] [Smooth G.target.left]
    [LocallyQuasiFinite (Stacks.AlgebraicGeometry.stabilizer G).hom]
    (u : G.objects.left) (hu : Stacks.AlgebraicGeometry.IsFiniteTypePoint u) :
    ∃ (Z : Scheme.{u}) (g : Z ⟶ G.objects.left) (W : G.objects.left.Opens),
      IsAffine Z ∧ IsImmersion g ∧ LocallyOfFinitePresentation g ∧ (W : Set G.objects.left).Nonempty ∧
      IsFinite ((pullback.snd g G.target.left ≫ G.source.left) ∣_ W) ∧
      Surjective ((pullback.snd g G.target.left ≫ G.source.left) ∣_ W) := by
  have cm {X Y : Scheme.{u}} (p : X ⟶ Y) [Smooth p] :
      ∃ hf : ∀ y : Y, IsLocallyNoetherian (p.fiber y),
        Stacks.AlgebraicGeometry.Scheme.Hom.IsCohenMacaulay p hf := by
    refine ⟨Stacks.AlgebraicGeometry.isLocallyNoetherian_fiber_of_locallyOfFinitePresentation p,
      (Stacks.AlgebraicGeometry.isCohenMacaulay_iff_flat_and_fibers p _).mpr ?_⟩
    exact ⟨inferInstance, Stacks.AlgebraicGeometry.isCohenMacaulay_fiber_of_smooth p⟩
  obtain ⟨Z, g, z, _, hZ, hg, hlfp, hflat, hfp, hqf, _⟩ :=
    Stacks.AlgebraicGeometry.exists_affine_slice_locallyQuasiFinite G u hu
      (cm G.source.left) (cm G.target.left)
  let f := pullback.snd g G.target.left ≫ G.source.left
  have : QuasiCompact g := quasiCompact_of_compactSpace g
  have : QuasiCompact f := inferInstanceAs
    (QuasiCompact (pullback.snd g G.target.left ≫ G.source.left))
  obtain ⟨D, hd, hfin⟩ := Stacks.AlgebraicGeometry.exists_dense_open_isFinite_of_quasiFinite f
  let sectionMap : Z ⟶ pullback g G.target.left :=
    pullback.lift (𝟙 Z) (g ≫ G.identity.left) (by
      rw [Category.id_comp, Category.assoc, identity_left_comp_target_left, Category.comp_id])
  have hopen : IsOpen (Set.range f) := f.isOpenMap.isOpen_range
  let W : G.objects.left.Opens := ⟨Set.range f, hopen⟩ ⊓ D
  refine ⟨Z, g, W, hZ, hg, hlfp, ?_, ?_, ?_⟩
  · exact hd.inter_open_nonempty _ hopen ⟨_, sectionMap z, rfl⟩
  · exact Stacks.AlgebraicGeometry.morphismRestrict_of_le @IsFinite f
      (show W ≤ D from inf_le_right) hfin
  · apply (AlgebraicGeometry.surjective_iff (f ∣_ W)).mpr
    intro y
    obtain ⟨x, hx⟩ : y.val ∈ Set.range f := y.property.1
    have hxW : x ∈ f ⁻¹ᵁ W := (f.mem_preimage).mpr (hx.symm ▸ y.property)
    exact ⟨⟨x, hxW⟩, Subtype.ext ((morphismRestrict_base_coe f W ⟨x, hxW⟩).trans hx)⟩

end HodgeAtoms.Stack
