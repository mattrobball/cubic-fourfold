module
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.family_contraction
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.Algebra.Category.ModuleCat.EpiMono
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u
open scoped Bicategory Pseudofunctor.StrongTrans
/-- A monomorphism of families induces a surjection on the sections representing lifts. -/
theorem bigJFixed_marked_lift_mono {X : StackInGroupoids.{u}} {n m : ℕ}
    (i : Fin n) (j : Fin m)
    (a : X.toSchPseudofunctor ⟶ markedCurveStack n)
    (b : X.toSchPseudofunctor ⟶ markedCurveStack m)
    (c : MarkedFamilyContraction (X := X) i j a b)
    {L₁ L₂ : StackFiniteLocallyFreeModule X}
    (h₁ : IsMarkedCotangentRepresentationAlong i a L₁)
    (h₂ : IsMarkedCotangentRepresentationAlong j b L₂)
    (hc : ∀ {R : CommRingCat.{u}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩), Mono (c.map x)) :
  let obj {R : CommRingCat.{u}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) :
      X.toSchPseudofunctor.CoGrothendieck := ⟨Spec R, x⟩
  let sections₁ {R : CommRingCat.{u}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) : ModuleCat.{u} R :=
    (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj (L₁.carrier.val.obj (op (obj x)))
  let sections₂ {R : CommRingCat.{u}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) : ModuleCat.{u} R :=
    (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj (L₂.carrier.val.obj (op (obj x)))
  ∃ φ : L₂.carrier ⟶ L₁.carrier,
    ∀ (R : CommRingCat.{u}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩),
      Function.Surjective (fun z : sections₂ x => (φ.val.app (op (obj x)) z : sections₁ x)) := by
  intro obj sections₁ sections₂
  obtain ⟨φ,hφ⟩ := markedFamilyContraction_carrier i j a b c h₁ h₂
  refine ⟨φ,?_⟩
  intro R x
  let f : sections₂ x ⟶ sections₁ x :=
    (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).map (φ.val.app (op (obj x)))
  suffices Epi f from (ModuleCat.epi_iff_surjective f).mp this
  constructor
  intro N u v huv
  obtain ⟨s,hs,hs'⟩ := hφ R x N u
  obtain ⟨t,ht,ht'⟩ := hφ R x N v
  have hst : s = t := by
    apply ((markedLift_arrow_iff j b h₂).choose R x N).symm.injective
    ext z
    exact (hs' z).symm.trans ((congrArg (fun m => m.hom z) huv).trans (ht' z))
  apply ((markedLift_arrow_iff i a h₁).choose R x N).injective
  apply Subtype.ext
  apply (CategoryTheory.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp (hc x) _)
  exact hs.symm.trans ((congrArg Subtype.val hst).trans ht)
end HodgeAtoms.Stack
