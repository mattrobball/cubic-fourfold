module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector

import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.orbit

public noncomputable section

open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- If images of a family of sections on affine étale charts detect equality of maps out of a module and each section lifts through a given map, its composite with the map to that module is epic. -/
theorem epi_of_sectionTests {X : StackInGroupoids.{0}} {B Z H : DifferentialStackModules X}
    (π : Z ⟶ H) (u : B ⟶ Z) {k : ℕ} (U : Fin k → AffineEtaleChart X)
    (s : ∀ i, Z.val.obj (op (U i).object))
    (hs : ∀ (W : DifferentialStackModules X) (g h : H ⟶ W),
      (∀ i, (π ≫ g).val.app (op (U i).object) (s i) =
        (π ≫ h).val.app (op (U i).object) (s i)) → g = h)
    (hu : ∀ i, ∃ t, u.val.app (op (U i).object) t = s i) :
    Epi (u ≫ π) := by
  refine ⟨fun {W} g h eq => hs W g h fun i => ?_⟩
  obtain ⟨t, ht⟩ := hu i
  rw [← ht]
  rw [Category.assoc, Category.assoc] at eq
  exact congrArg (fun q : B ⟶ W => q.val.app (op (U i).object) t) eq

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- On a separated finite type complex DM stack with a split torus action and DM action and triple products, let a termwise linearized complex have equivariant differentials and quasi-coherent terms in nonnegative degrees. Suppose finitely many affine étale cycle sections detect maps out of zeroth homology and lift through an ordinary map to cycles from a linearized bundle. Then a linearized bundle maps equivariantly into degree zero through cycles and surjects on zeroth homology. -/
theorem equivariantCycleMap {M : StackOver (Spec (CommRingCat.of ℂ))}
    (hM : IsDeligneMumford M.X) (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack M)
    (hsep : dmFiniteTypeProperStacks.IsSeparatedStack M)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T)
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (a : DmStackGroupAction (G := T.X) M.X M.toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct T.X M).X)
    (ht : IsDeligneMumford (tripDom (G := T.X) M.toBase)) :
    let S := Spec (CommRingCat.of ℂ)
    let projection := groupSchemeActionProjectionPseudofunctor T.X M
    ∀ (C : CochainComplex (DifferentialStackModules M.X) ℤ)
      (l : ∀ i : ℤ, DmStackModuleLinearization S T.X hM a hG ht (C.X i))
      (hl : ∀ i : ℤ,
        (dmModulePullback projection hM hG).map (C.d i (i + 1)) ≫
            (l (i + 1)).lin.hom =
          (l i).lin.hom ≫ (dmModulePullback a.smul hM hG).map (C.d i (i + 1)))
      (hq : ∀ i : ℤ, 0 ≤ i → SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor)) (C.X i))
      (k : ℕ) (U : Fin k → AffineEtaleChart M.X)
      (s : ∀ i, (C.cycles 0).val.obj (op (U i).object))
      (hs : ∀ (W : DifferentialStackModules M.X) (g h : C.homology 0 ⟶ W),
        (∀ i, (C.homologyπ 0 ≫ g).val.app (op (U i).object) (s i) =
          (C.homologyπ 0 ≫ h).val.app (op (U i).object) (s i)) → g = h)
      (B : DifferentialStackModules M.X)
      (hB : SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor)) B)
      (b : DmStackModuleLinearization S T.X hM a hG ht B)
      (u : B ⟶ C.cycles 0)
      (hu : ∀ i, ∃ t, u.val.app (op (U i).object) t = s i),
      ∃ (B : DifferentialStackModules M.X)
        (_ : SheafOfModules.isFiniteLocallyFree
          (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor)) B)
        (b : DmStackModuleLinearization S T.X hM a hG ht B)
        (u : B ⟶ C.cycles 0),
        Epi (u ≫ C.homologyπ 0) ∧
        (dmModulePullback projection hM hG).map (u ≫ C.iCycles 0) ≫
          (l 0).lin.hom =
          b.lin.hom ≫ (dmModulePullback a.smul hM hG).map (u ≫ C.iCycles 0) := by
  intro S projection C l hl hq k U s hs B hB b u hu
  refine Exists.elim (
    equivariantOrbitSpan (X := M) hM hft hsep T hT a hG ht B (C.X 0) (C.X 1)
      hB (hq 0 le_rfl) (hq 1 (by decide)) b (l 0) (l 1) (C.d 0 1) (hl 0)
      (u ≫ C.iCycles 0) (by rw [Category.assoc, C.iCycles_d, Limits.comp_zero])) ?_
  rintro E ⟨hE, e, j, w, hj, hw, he⟩
  have hn : (ComplexShape.up ℤ).next 0 = 1 := ComplexShape.next_eq' _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl)
  let z := C.liftCycles (i := 0) w 1 hn hw
  have hz : z ≫ C.iCycles 0 = w := C.liftCycles_i w 1 hn hw
  have hju : j ≫ z = u := by
    apply (cancel_mono (C.iCycles 0)).mp
    rw [Category.assoc, hz, hj]
  refine ⟨E, hE, e, z, ?_, by rw [hz]; exact he⟩
  have huπ := epi_of_sectionTests (C.homologyπ 0) u U s hs hu
  have : Epi (j ≫ z ≫ C.homologyπ 0) := by rw [← Category.assoc, hju]; exact huπ
  exact epi_of_epi j _

end HodgeAtoms
