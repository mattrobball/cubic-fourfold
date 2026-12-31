module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.comp_left_hom
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.id_left_hom
import TauCeti.AlgebraicGeometry.Noetherian

public section
open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- A periodic pointed symmetry in characteristic zero acting trivially
on the represented marked cotangent line fixes the component through
the marking, as tested on any integral scheme mapping to that component. -/
theorem bigJFixed_line_component {K : Type} [Field K] [CharZero K] {n : ℕ}
    (C : PointedPrestableFamily (Spec (.of K)) n) (i : Fin n)
    (hG : IsGroupoidValued (markedCurveStack.{0} n))
    (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
    (L : StackFiniteLocallyFreeModule (⟨markedCurveStack.{0} n,hG,hS⟩ : StackInGroupoids))
    (hL : IsPrestableMarkedCotangentRepresentation i hG hS L)
    (x : MarkedCurveSections.Family n (Spec (.of K)))
    (e : MarkedCurveFamily.ofPointed C ≅ MarkedCurveSections.familyOf x)
    (φ : C ≅ C) (m : ℕ) (hm : m ≠ 0) (per : End.of φ.hom.hom ^ m = 1) :
    let X : (markedCurveStack n).CoGrothendieck := ⟨Spec (.of K),x⟩
    ∀ t : X ⟶ X, t.base = 𝟙 _ → (∀ a, L.carrier.val.map t.op a = a) →
    let arrow := (MarkedCurveSections.familyHom t.fiber).left.hom ≫
      pullback.fst (MarkedCurveSections.familyOf x).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
    yoneda.map φ.hom.hom = e.hom.1.left.hom ≫ arrow ≫ e.inv.1.left.hom →
    ∀ {Z : Scheme.{0}} [IsIntegral Z] (j : Z ⟶ C.total),
      C.marking i (IsLocalRing.closedPoint K) ∈ Set.range j → j ≫ φ.hom.hom = j := by
  intro X t ht h arrow hφ Z _ j hj
  let z := C.marking i (IsLocalRing.closedPoint K)
  have : IsLocallyNoetherian C.total := LocallyOfFiniteType.isLocallyNoetherian C.toBase
  obtain ⟨a,_⟩ := Spec.map_surjective (C.total.fromSpecStalk z ≫ C.toBase)
  have unit : IsUnit (m : C.total.presheaf.stalk z) := by
    have hu := (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm : (m : K) ≠ 0)).map a.hom
    simpa using hu
  refine bigJFixed_marked_component C.toBase (C.marking i) (C.marking_comp_toBase i)
    φ.hom.hom φ.hom.hom_comp_toBase (φ.hom.marking_comp_hom i) m per unit ?_ j hj
  intro N v hv hz
  let : Module (MulOpposite K) N := Module.compHom N (RingEquiv.toOpposite K).symm.toRingHom
  let : IsCentralScalar K N := ⟨fun _ _ => rfl⟩
  let D := Spec (.of (TrivSqZeroExt K N))
  let zero : Spec (.of K) ⟶ D :=
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K N).toRingHom)
  let w := e.hom.1.left.hom.app (op D) v
  have base : e.hom.1.left.hom ≫ (MarkedCurveSections.familyOf x).space.hom.hom =
      yoneda.map C.toBase := congrArg InducedCategory.Hom.hom (Over.w e.hom.1)
  have mark : yoneda.map (C.marking i) ≫ e.hom.1.left.hom =
      ((MarkedCurveSections.familyOf x).marking i).hom :=
    congrArg InducedCategory.Hom.hom (e.hom.2 i)
  have proj : (MarkedCurveSections.familyOf x).space.hom.hom.app (op D) w = v ≫ C.toBase :=
    congrArg (fun η => η.app (op D) v) base
  have red : (MarkedCurveSections.familyOf x).space.left.obj.map zero.op w =
      ((MarkedCurveSections.familyOf x).marking i).hom.app (op (Spec (.of K))) (𝟙 _) := by
    have nat : (MarkedCurveSections.familyOf x).space.left.obj.map zero.op w =
        e.hom.1.left.hom.app (op (Spec (.of K))) (zero ≫ v) :=
      congrArg (fun f => f v) (e.hom.1.left.hom.naturality zero.op).symm
    have b := congrArg (fun η => η.app (op (Spec (.of K))) (𝟙 (Spec (.of K)))) mark
    rw [nat,show zero ≫ v = C.marking i from hz]
    simpa using! b
  let l : markedCurveInfinitesimalLifts (MarkedCurveSections.familyOf x) i N :=
    ⟨w,proj.trans hv,red⟩
  have fixed : arrow.app (op D) w = w := bigJFixed_marked_lifts i hG hS L hL (.of K) x t ht h N l
  have comp : e.hom.1.left.hom ≫ e.inv.1.left.hom = 𝟙 _ := by
    rw [← MarkedCurveFamily.comp_left_hom,e.hom_inv_id,MarkedCurveFamily.id_left_hom]
  have eq : v ≫ φ.hom.hom = e.inv.1.left.hom.app (op D) (arrow.app (op D) w) :=
    congrArg (fun η => η.app (op D) v) hφ
  rw [eq,fixed]
  exact congrArg (fun η => η.app (op D) v) comp

end HodgeAtoms
