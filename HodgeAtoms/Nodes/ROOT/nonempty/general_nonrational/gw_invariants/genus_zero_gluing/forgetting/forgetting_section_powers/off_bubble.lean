module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_off_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat_uniqueness
import StacksFrontier.AlgebraicGeometry.F6Rank136.ExceptionalCurveContractionIsoOffCurve
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.FiniteFibre
import StacksFrontier.Deformation.Examples.Geometric.SchemeMorphismSourceLift

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms
universe u

/-- The contraction induces a bijection on test points away from the image
of the forgotten marking, including for nonreduced test schemes. -/
theorem existsUnique_lift_off_forgotten_mark {V S : Scheme.{u}}
    {q : V ⟶ S} {n m : ℕ} {F : PrestableMap q n} {G : PrestableMap q m} {a : Fin n}
    {r : F.curve.total ⟶ G.curve.total} {hr : r ≫ G.curve.toBase = F.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G a r hr)
    (hF : Stack.GenusZero F.curve.toBase) (hG : Stack.GenusZero G.curve.toBase)
    {i : Fin m} (ha : F.curve.marking a ≫ r = G.curve.marking i)
    {T : Scheme.{u}} (y : T ⟶ G.curve.total)
    (hy : ∀ t : T, y t ∉ Set.range (G.curve.marking i)) :
    ∃! z : T ⟶ F.curve.total, z ≫ r = y := by
  have : IsProper F.curve.toBase := F.curve.prestableFamily.toIsProper
  have : IsProper G.curve.toBase := G.curve.prestableFamily.toIsProper
  have : IsProper (r ≫ G.curve.toBase) := by rw [hr]; infer_instance
  have : IsProper r := IsProper.of_comp r G.curve.toBase
  have hIso := Stacks.AlgebraicGeometry.Scheme.isIso_app_of_isIso_unitToPushforwardUnit r
    (isIso_unitToPushforwardUnit_of_isForgottenMarkFiberContraction hfib hF hG)
  have : ∀ U, IsIso (r.c.app U) := fun U => hIso U.unop
  have : IsIso r.c := NatIso.isIso_of_isIso_app _
  let W : G.curve.total.Opens := ⟨(Set.range (G.curve.marking i))ᶜ,
    (G.curve.marking i).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have : IsIso (r ∣_ W) := by
    refine Stacks.AlgebraicGeometry.isIso_morphismRestrict_of_isIso_c_of_quasiFiniteAt r W ?_
    intro x hx
    exact Stacks.AlgebraicGeometry.quasiFiniteAt_of_finite_preimage r (r x)
      (finite_preimage_of_isForgottenMarkFiberContraction hfib (r x) (by rw [ha]; exact hx)) x rfl
  have hsub : Set.range y ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t,rfl⟩
    exact hy t
  let l := IsOpenImmersion.lift W.ι y hsub
  have hl : l ≫ W.ι = y := IsOpenImmersion.lift_fac _ _ _
  let v := l ≫ inv (r ∣_ W)
  have hv : v ≫ (r ∣_ W) = l := by unfold v; rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨v ≫ (r ⁻¹ᵁ W).ι, ?_, ?_⟩
  · change (v ≫ (r ⁻¹ᵁ W).ι) ≫ r = y
    rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, hv, hl]
  · intro z hz
    have sq := isPullback_morphismRestrict r W
    have eq : sq.lift l z (hl.trans hz.symm) = v :=
      (cancel_mono (r ∣_ W)).mp ((sq.lift_fst _ _ _).trans hv.symm)
    exact (sq.lift_snd l z (hl.trans hz.symm)).symm.trans (congrArg (· ≫ (r ⁻¹ᵁ W).ι) eq)

end HodgeAtoms
