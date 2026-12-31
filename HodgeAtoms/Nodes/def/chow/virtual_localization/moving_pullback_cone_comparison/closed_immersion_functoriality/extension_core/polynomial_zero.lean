module

public import HodgeAtoms.Nodes.def.chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat_helpers.bundle_pullback_map_iso
public import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.fibre_cartesian
import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_map_iso
public import Mathlib.Algebra.MvPolynomial.CommRing
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.excess_unique_cartesian
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.stack_chart_tools
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack_hom_t
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The polynomial zero is the pullback of the stack zero section as
soon as the universal vector on this test vanishes. -/
theorem coneSpecialization_polynomialZero {X : StackInGroupoids.{0}} {hX : IsDeligneMumford X}
    {d : ℕ} {L : StackFiniteLocallyFreeModule X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX d L)
    {R σ : Type} [CommRing R]
    (t : StackInGroupoids.Hom (schemeStack (Spec (.of R))) X)
    (v : StackInGroupoids.Hom (schemeStack (Spec (.of (MvPolynomial σ R)))) V.total) :
    let π := Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := σ) (R := R)))
    let z := Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (RingHom.id R) (fun _ : σ => 0)))
    let y : V.total.toSchPseudofunctor.CoGrothendieck :=
      ⟨Spec (.of R), (v.app ⟨op (Spec (.of R))⟩).toFunctor.obj ⟨⟨z⟩⟩⟩
    IsTwoCartesian v (schemeStackMap π) V.proj t →
    V.universal.1 (op y) = (0 : L.carrier.val.obj (op ((map V.proj).obj y))) →
    IsTwoCartesian t (schemeStackMap z) V.zero v ∧
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (t.vcomp V.zero) ((schemeStackMap z).vcomp v)) := by
  intro π z y sq hy
  let Z := Spec (.of R)
  let b := (schemeStackMap z).vcomp v
  have ez : z ≫ π = 𝟙 _ := by
    unfold z π
    rw [← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact MvPolynomial.eval₂Hom_C _ _ _
  have e : (schemeStackMap z).vcomp (schemeStackMap π) =
      Pseudofunctor.StrongTrans.id (schemeStack Z).toSchPseudofunctor := by
    rw [← schemeStackMap_comp_eq, ez, schemeStackMap_id_eq]
  have ep : V.zero.vcomp V.proj = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor := V.proj_zero
  obtain ⟨δ⟩ := nonempty_vcomp_iso_of_isTwoCartesian sq (schemeStackMap z)
  rw [e] at δ
  have θ : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((t.vcomp V.zero).vcomp V.proj) (b.vcomp V.proj) := by
    rw [strongTrans_vcomp_assoc, ep]
    let t₀ : (schemeStack Z).toSchPseudofunctor ⟶ X.toSchPseudofunctor := t
    exact (ρ_ t₀) ≪≫ (λ_ t₀).symm ≪≫ δ.symm
  have hh : ∀ w : (schemeStack Z).toSchPseudofunctor.CoGrothendieck,
      V.universal.1 (op ((map b).obj w)) =
        (0 : L.carrier.val.obj (op ((map V.proj).obj ((map b).obj w)))) := by
    rintro ⟨T,⟨⟨f⟩⟩⟩
    let l := (map b).map (schemeStackHomT T f)
    refine (V.universal.2 l.op).symm.trans ?_
    have h : V.universal.1 (op ((map b).obj ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩)) =
        (0 : L.carrier.val.obj (op ((map V.proj).obj ((map b).obj ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩)))) := by
      let P := fun w : V.total.toSchPseudofunctor.CoGrothendieck =>
        V.universal.1 (op w) = (0 : L.carrier.val.obj (op ((map V.proj).obj w)))
      change P ⟨Z, (v.app ⟨op Z⟩).toFunctor.obj ⟨⟨𝟙 Z ≫ z⟩⟩⟩
      rw [Category.id_comp]
      exact hy
    rw [h]
    exact map_zero (L.carrier.val.map ((map V.proj).map l).op).hom
  obtain ⟨γ, -⟩ := exists_iso_of_bundleTotal_universal_eq_withCell hX L V (t.vcomp V.zero) b θ
    (fun w => by
      rw [hh]
      exact (V.zero_universal ((map t).obj w)).trans
        (map_zero (L.carrier.val.map ((coGrothendieckMapIso θ).hom.app w).op).hom).symm)
  exact ⟨isTwoCartesian_of_zero_components (isTwoCartesian_swap sq) (eqToIso ep)
    ⟨eqToIso e⟩ ⟨γ.symm⟩, ⟨γ⟩⟩
end HodgeAtoms.Stack
