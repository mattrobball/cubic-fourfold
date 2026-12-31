module
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation
public import HodgeAtoms.Nodes.Concepts.marked_curve_infinitesimal_lifts
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
public import TauCeti.RingTheory.PicardGroup.RankOne
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
/-- The sections representing the marked cotangent line on an affine test form an invertible module. -/
theorem bigJFixed_line_invertible {n : ℕ} (i : Fin n)
    (hG : IsGroupoidValued (markedCurveStack.{0} n))
    (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
    (L : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG,hS⟩)
    (h : IsPrestableMarkedCotangentRepresentation i hG hS L) :
    let obj {R : CommRingCat.{0}} (x : Family n (Spec R)) :
        (markedCurveStack n).CoGrothendieck := ⟨Spec R, x⟩
    let sections {R : CommRingCat.{0}} (x : Family n (Spec R)) : ModuleCat.{0} R :=
      (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj (L.carrier.val.obj (op (obj x)))
    ∀ (R : CommRingCat.{0}) (x : Family n (Spec R)), Module.Invertible R (sections x) := by
  intro obj sections R x
  let y := obj x
  let E : FiniteLocallyFreeSheaf (Spec R) :=
    (FiniteLocallyFreeSheaf.pullback (𝟙 y : y ⟶ y).base).obj (L.pullback y)
  let e := (PresheafOfModules.evaluation _ (op (Over.mk (𝟙 y)))).mapIso (L.pullbackIso y)
  let l : moduleSpecΓFunctor.obj E.obj ≅ sections x := by
    unfold E
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj]
    exact (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).mapIso e.symm
  have hinv : Module.Invertible R (moduleSpecΓFunctor.obj E.obj) := by
    obtain ⟨hf,hp⟩ := E.finite_projective_moduleSpecΓ
    refine Module.invertible_iff_rankAtStalk_eq_one.mpr ⟨hf,hp,fun p => ?_⟩
    rw [← E.rank_apply_eq_rankAtStalk]
    unfold E
    rw [FiniteLocallyFreeSheaf.rank_pullback_apply]
    exact IsPrestableMarkedCotangentRepresentation.rank_eq_one i hG hS h y _
  exact Module.Invertible.congr l.toLinearEquiv

end HodgeAtoms.Stack
