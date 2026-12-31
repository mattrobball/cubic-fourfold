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

import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution_helpers
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.linearized.api
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

public noncomputable section

open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans ZeroObject

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- For a smooth affine group of finite presentation acting on a complex DM stack with DM action and triple products, the biproduct of two linearized modules admits a linearization making both projections equivariant. -/
theorem dmOrbitBiprod {X : StackOver (Spec (CommRingCat.of ℂ))}
    (hX : IsDeligneMumford X.X)
    (T : Grp (Over (Spec (.of ℂ))))
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (a : DmStackGroupAction (G := T.X) X.X X.toBase)
    (hp : IsDeligneMumford (groupSchemeActionProduct T.X X).X)
    (ht : IsDeligneMumford (tripDom (G := T.X) X.toBase)) :
    let S := Spec (CommRingCat.of ℂ)
    let R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)
    let P := dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X X) hX hp
    let A := dmModulePullback a.smul hX hp
    let L := DmStackModuleLinearization S T.X hX a hp ht
    ∀ (B E : DifferentialStackModules X.X) (b : L B) (e : L E),
      ∃ z : L (Limits.biprod B E),
        P.map Limits.biprod.fst ≫ b.lin.hom = z.lin.hom ≫ A.map Limits.biprod.fst ∧
        P.map Limits.biprod.snd ≫ e.lin.hom = z.lin.hom ≫ A.map Limits.biprod.snd := by
  classical
  cases X with
  | mk XS tS =>
    dsimp only
    intro B E b e
    have hAadd : (dmModulePullback a.smul hX hp).Additive :=
      dmModulePullback_additive a.smul hX hp
    let Z₀ : DifferentialStackModules XS := 0
    have hZ₀ : Limits.IsZero Z₀ := Limits.isZero_zero (C := DifferentialStackModules XS)
    let m : DmStackModuleLinearization (Spec (CommRingCat.of ℂ)) T.X hX a hp ht Z₀ :=
      dmStackModuleLinearization_of_isZero (S := Spec (CommRingCat.of ℂ)) (G := T.X) (X := XS)
        (toBase := tS) (action := a) hX hp ht hZ₀
    have hcomm : (Limits.biprod.fst : Limits.biprod B E ⟶ B) ≫ (0 : B ⟶ Z₀) =
        (Limits.biprod.snd : Limits.biprod B E ⟶ E) ≫ (0 : E ⟶ Z₀) := by
      simp
    have hlim : Limits.IsLimit (Limits.PullbackCone.mk (f := (0 : B ⟶ Z₀)) (g := (0 : E ⟶ Z₀))
        (W := Limits.biprod B E)
        (fst := (Limits.biprod.fst : Limits.biprod B E ⟶ B))
        (snd := (Limits.biprod.snd : Limits.biprod B E ⟶ E)) hcomm) :=
      Limits.PullbackCone.IsLimit.mk (W := Limits.biprod B E)
        (fst := (Limits.biprod.fst : Limits.biprod B E ⟶ B))
        (snd := (Limits.biprod.snd : Limits.biprod B E ⟶ E)) hcomm
        (fun s => Limits.biprod.lift s.fst s.snd)
        (fun s => Limits.biprod.lift_fst s.fst s.snd)
        (fun s => Limits.biprod.lift_snd s.fst s.snd)
        (fun s m' hmf hms => Limits.biprod.hom_ext m' (Limits.biprod.lift s.fst s.snd)
          (by rw [hmf, Limits.biprod.lift_fst])
          (by rw [hms, Limits.biprod.lift_snd]))
    have hsq : IsPullback (Limits.biprod.fst : Limits.biprod B E ⟶ B)
        (Limits.biprod.snd : Limits.biprod B E ⟶ E)
        (0 : B ⟶ Z₀) (0 : E ⟶ Z₀) :=
      IsPullback.of_isLimit hlim
    have hAZ : Limits.IsZero ((dmModulePullback a.smul hX hp).obj Z₀) :=
      Functor.map_isZero (dmModulePullback a.smul hX hp) hZ₀
    have hf : (dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X ⟨XS, tS⟩) hX hp).map
          (0 : B ⟶ Z₀) ≫ m.lin.hom =
        b.lin.hom ≫ (dmModulePullback a.smul hX hp).map (0 : B ⟶ Z₀) :=
      hAZ.eq_of_tgt _ _
    have hg : (dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X ⟨XS, tS⟩) hX hp).map
          (0 : E ⟶ Z₀) ≫ m.lin.hom =
        e.lin.hom ≫ (dmModulePullback a.smul hX hp).map (0 : E ⟶ Z₀) :=
      hAZ.eq_of_tgt _ _
    obtain ⟨n, hn₁, hn₂⟩ := equivariantPullbackLinearization
      (S := Spec (CommRingCat.of ℂ)) (G := T.X) (X := XS) (t := tS)
      (hX := hX) (a := a) (hp := hp) (ht := ht)
      (p := (Limits.biprod.fst : Limits.biprod B E ⟶ B))
      (d := (Limits.biprod.snd : Limits.biprod B E ⟶ E))
      (f := (0 : B ⟶ Z₀)) (g := (0 : E ⟶ Z₀))
      (sq := hsq) (l := b) (b := e) (m := m) (hf := hf) (hg := hg)
    exact ⟨n, hn₁, hn₂⟩

end HodgeAtoms
