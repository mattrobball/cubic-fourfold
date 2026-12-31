module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.equivariant_resolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.open_piece_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.equivariant_projective_completion.torus_geometrically_irreducible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import Hironaka.Scheme.ProjectiveBundle.Proper
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Smooth

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- The product of the multiplicative group with an integral complex scheme is integral. -/
theorem isIntegral_torus_prod (X : Over 𝐒) [AlgebraicGeometry.IsIntegral X.left] :
    AlgebraicGeometry.IsIntegral (𝐆 ⊗ X).left := by
  have : Smooth 𝐆.hom :=
    (TauCeti.DiagonalizableGroup.smooth_groupScheme_iff ℂ 1 _).mpr fun g hg => by simpa using hg
  have : GeometricallyIrreducible 𝐆.hom := torus_geometricallyIrreducible
  let g : (𝐆 : Over 𝐒).left ⟶ 𝐒 := (𝐆 : Over 𝐒).hom
  let x : X.left ⟶ 𝐒 := X.hom
  have hg : Smooth g := ‹Smooth 𝐆.hom›
  have hg' : GeometricallyIrreducible g := ‹GeometricallyIrreducible 𝐆.hom›
  have h1 : IrreducibleSpace (pullback g x : Scheme) := inferInstance
  have h2 : IsReduced (pullback g x : Scheme) := isReduced_of_smooth (pullback.snd g x)
  exact isIntegral_of_irreducibleSpace_of_isReduced (pullback g x)

/-- An integral complex variety with an action of the multiplicative group has an equivariant
projective resolution to which every smooth equivariant open piece lifts, as the full preimage. -/
@[blueprint "resolution_open_pieces"]
theorem exists_resolution_lifting_open_pieces (W : Over 𝐒) [ModObj 𝐆 W]
    [AlgebraicGeometry.IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom]
    [QuasiCompact W.hom] :
    ∃ (Z : Over 𝐒) (_ : ModObj 𝐆 Z) (π : Z ⟶ W),
      AlgebraicGeometry.IsIntegral Z.left ∧ Smooth Z.hom ∧ IsGrothendieckProjective π.left ∧
      IsModHom 𝐆 π ∧
      ∀ (L : Over 𝐒) [ModObj 𝐆 L] (k : L ⟶ W) [IsModHom 𝐆 k] [IsOpenImmersion k.left]
        [Smooth L.hom],
        ∃ k' : L ⟶ Z, k' ≫ π = k ∧ IsOpenImmersion k'.left ∧ IsModHom 𝐆 k' ∧
          IsPullback k'.left (𝟙 L.left) π.left k.left ∧
          Set.range k'.left = π.left ⁻¹' Set.range k.left ∧
          ∀ {X : Over 𝐒} (s : X ⟶ L), IsClosedImmersion (s ≫ k).left →
            IsClosedImmersion (s ≫ k').left := by
  let : ModObj 𝐆 (Over.mk W.hom) := ‹ModObj 𝐆 W›
  obtain ⟨Y, r, act, h1, h2, h3, h4, h5⟩ := exists_equivariant_resolution W.hom
  let Z : Over 𝐒 := Over.mk (r ≫ W.hom)
  let π : Z ⟶ W := Over.homMk r rfl
  have hm : IsModHom 𝐆 π := h4
  have hsep : IsSeparated π.left := inferInstanceAs (IsSeparated r)
  have hiso : IsIso (π.left ∣_ W.hom.smoothLocus) := h5
  refine ⟨Z, act, π, h1, h3, h2, hm, ?_⟩
  intro L _ k _ _ _
  have hk : ∀ x, k.left x ∈ W.hom.smoothLocus := by
    intro x
    have h6 := Scheme.Hom.preimage_smoothLocus_eq k.left W.hom
    have h7 : (k.left ≫ W.hom).smoothLocus = ⊤ := by
      have : Smooth (k.left ≫ W.hom) := by rw [Over.w k]; infer_instance
      exact Scheme.Hom.smoothLocus_eq_top _
    rw [h7] at h6
    change x ∈ k.left ⁻¹ᵁ W.hom.smoothLocus
    rw [h6]
    trivial
  obtain ⟨k', e1, e2, e3, e4, e5⟩ := exists_equivariant_openImmersion_lift 𝐆 π W.hom.smoothLocus k hk
  refine ⟨k', e1, e2, e3, ?_, e4, fun s hs => (e5 s hs).1⟩
  refine (IsOpenImmersion.isPullback (𝟙 L.left) k'.left k.left π.left ?_ ?_).flip
  · rw [Category.id_comp]
    exact congrArg CommaMorphism.left e1
  · exact TopologicalSpace.Opens.ext e4.symm

end HodgeAtoms
