module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.section_epi
import StacksFrontier.AlgebraicGeometry.SymGenDegreeOne.Unit
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Surjective linear maps take spanning families to spanning families. -/
theorem qrrMapSpan {R A B : Type} [CommRing R] [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] (f : A →ₗ[R] B) (hf : Function.Surjective f) {I : Type}
    (s : I → A) (h : Submodule.span R (Set.range s) = ⊤) :
    Submodule.span R (Set.range (fun i => f (s i))) = ⊤ := by
  change Submodule.span R (Set.range (f ∘ s)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, h, Submodule.map_top, LinearMap.range_eq_top.mpr hf]

/-- Sections of a stack bundle at an object that span on every field restriction of the object generate its scheme realization. -/
theorem qrrStackEpi {B : StackInGroupoids.{0}} (E : StackFiniteLocallyFreeModule B)
    (x : B.toSchPseudofunctor.CoGrothendieck) {I : Type} [Finite I]
    (s : I → E.carrier.val.obj (op x))
    (h : ∀ (K : Type) [Field K] (g : Spec (.of K) ⟶ x.base),
      let y := domainCartesianLift (F := B.toSchPseudofunctor) x.fiber g
      let p : y ⟶ x := cartesianLift x.fiber g
      Submodule.span Γ(Spec (.of K), ⊤) (Set.range fun i =>
        (show E.carrier.val.obj (op y) from (E.carrier.val.map p.op).hom (s i))) = ⊤) :
    ∃ φ : SheafOfModules.free I ⟶ (E.pullback x).obj, Epi φ := by
  let M := (E.pullback x).obj
  let b : I → Γ((Scheme.Modules.pullback (𝟙 x.base)).obj M, ⊤) :=
    fun i => ((E.pullbackIso x).hom.app (op (Over.mk (𝟙 x)))).hom (s i)
  apply qrrBigEpi M b
  intro K _ g
  let y := domainCartesianLift (F := B.toSchPseudofunctor) x.fiber g
  let p : y ⟶ x := cartesianLift x.fiber g
  let l : Over.mk p ⟶ Over.mk (𝟙 x) := Over.homMk p (Category.comp_id p)
  let a := (E.pullbackIso x).hom.app (op (Over.mk p))
  have ha : Function.Surjective a := (ConcreteCategory.bijective_of_isIso a).2
  let t : I → E.carrier.val.obj (op y) := fun i => (E.carrier.val.map p.op).hom (s i)
  have ht := qrrMapSpan (R := Γ(Spec (.of K), ⊤)) a.hom ha t (h K g)
  let b' : Over.mk g ⟶ Over.mk (𝟙 x.base) := Over.homMk g (Category.comp_id g)
  have eq : (fun i => M.bigSectionsRestrict b' (b i)) = (fun i => a.hom (t i)) := by
    funext i
    exact (PresheafOfModules.naturality_apply (E.pullbackIso x).hom l.op (s i)).symm
  dsimp only
  rw [eq]
  exact ht

end HodgeAtoms
