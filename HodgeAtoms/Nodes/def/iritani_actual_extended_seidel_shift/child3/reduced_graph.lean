module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.complex_point_lift
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Basic
import TauCeti.CategoryTheory.Comma.Over
import StacksFrontier.AlgebraicGeometry.Scheme.Reduction
import StacksFrontier.AlgebraicGeometry.Morphisms.DimensionFormula.FunctionField
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GenericResidueFieldOfSpec
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.BlowUpResidueField
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.CompletionVanishingDescends
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.TraceFormulaSmoothCurveReduction
import StacksFrontier.FieldTheory.PurelyInseparable.StacksDefinition
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)

/-- A proper morphism hitting every complex point is surjective. -/
theorem seidelComplexPointSurjective {X Y : Over S} [LocallyOfFiniteType Y.hom]
    (p : X ⟶ Y) [IsProper p.left] (h : Function.Surjective (Point.map p)) :
    Surjective p.left := by
  haveI : JacobsonSpace Y.left := LocallyOfFiniteType.jacobsonSpace Y.hom
  refine ⟨fun y => ?_⟩
  by_contra hy
  have ho : IsOpen (Set.range p.left)ᶜ := p.left.isClosedMap.isClosed_range.isOpen_compl
  obtain ⟨z,hz,hzc⟩ := nonempty_inter_closedPoints (Z := (Set.range p.left)ᶜ)
    ⟨y,hy⟩ ho.isLocallyClosed
  let q := (pointEquivClosedPoint Y.hom).symm ⟨z,hzc⟩
  obtain ⟨u,hu⟩ := h (Over.homMk q.val q.property)
  have he := congrArg (fun r : ComplexPoint Y => r.left (IsLocalRing.closedPoint ℂ)) hu
  exact hz ⟨u.left (IsLocalRing.closedPoint ℂ), he.trans
    (congrArg Subtype.val ((pointEquivClosedPoint Y.hom).apply_symm_apply ⟨z,hzc⟩))⟩

/-- At the generic point of an integral complex variety, radicial dominance
induces an isomorphism of fields. -/
theorem seidelRadicialBirational {X Y : Over S} [IsIntegral X.left] [IsIntegral Y.left]
    (p : X ⟶ Y) [UniversallyInjective p.left] [Surjective p.left] :
    Stacks.AlgebraicGeometry.IsBirational p.left := by
  have hg := Stacks.AlgebraicGeometry.genericPoint_eq_of_isDominant p.left
  constructor
  · rw [genericPoints_eq_singleton, genericPoints_eq_singleton, ← hg]
    exact Set.bijOn_singleton.mpr rfl
  intro x hx
  rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hx
  subst x
  let x := genericPoint X.left
  let y := p.left x
  let α := ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ Y.hom.appTop ≫
    Y.left.evaluation ⊤ y trivial).hom
  letI : CharZero (Y.left.residueField y) := charZero_of_injective_ringHom α.injective
  letI := (p.left.residueFieldMap x).hom.toAlgebra
  have ht : UniversallyInjective p.left ↔ Function.Injective p.left ∧
      ∀ z, (p.left.residueFieldMap z).hom.IsPurelyInseparable :=
    (tfae_universallyInjective p.left).out 1 3
  have hi := (ht.mp inferInstance).2 x
  haveI : IsIso (p.left.residueFieldMap x) :=
    (Stacks.AlgebraicGeometry.isIso_residueFieldMap_iff_surjective p.left x).mpr
      ((Stacks.isPurelyInseparable_iff_surjective_algebraMap_of_charZero
        (Y.left.residueField y) (X.left.residueField x)).mp hi)
  haveI : IsIso (Y.left.residue (p.left x)) := by
    unfold x
    rw [hg]
    exact Stacks.AlgebraicGeometry.isIso_residue_genericPoint _
  haveI : IsIso (X.left.residue x) := Stacks.AlgebraicGeometry.isIso_residue_genericPoint _
  have he : p.left.stalkMap x = Y.left.residue (p.left x) ≫ p.left.residueFieldMap x ≫
      inv (X.left.residue x) := by
    rw [← Category.assoc, Scheme.residue_residueFieldMap, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  change IsIso (p.left.stalkMap x)
  rw [he]
  infer_instance

/-- A proper bijection on complex points from a reduced scheme to an integral
smooth variety is an isomorphism. -/
theorem isIsoOfProperBijectiveComplexPoints {X Y : Over S}
    [IsReduced X.left] [IsIntegral Y.left] [Smooth Y.hom]
    (p : X ⟶ Y) [IsProper p.left] (h : Function.Bijective (Point.map p)) :
    IsIso p.left := by
  haveI : Surjective p.left := seidelComplexPointSurjective p h.2
  haveI : UniversallyInjective p.left := by
    apply (UniversallyInjective.iff_diagonal p.left).mpr
    let Z : Over S := Over.mk (pullback.fst p.left p.left ≫ X.hom)
    let a : Z ⟶ X := Over.homMk (pullback.fst p.left p.left)
    let b : Z ⟶ X := Over.homMk (pullback.snd p.left p.left) (by
      change pullback.snd p.left p.left ≫ X.hom = pullback.fst p.left p.left ≫ X.hom
      rw [← p.w, ← Category.assoc, ← Category.assoc, pullback.condition])
    let d : X ⟶ Z := Over.homMk (pullback.diagonal p.left) (by
      change pullback.diagonal p.left ≫ pullback.fst p.left p.left ≫ X.hom = _
      simp)
    haveI : LocallyOfFiniteType X.hom := by rw [← p.w]; infer_instance
    haveI : LocallyOfFiniteType Z.hom :=
      inferInstanceAs (LocallyOfFiniteType (pullback.fst p.left p.left ≫ X.hom))
    haveI : IsProper d.left := inferInstanceAs (IsProper (pullback.diagonal p.left))
    refine seidelComplexPointSurjective d (fun z => ⟨z ≫ a,?_⟩)
    have hab : z ≫ a = z ≫ b := by
      apply h.1
      have e : a ≫ p = b ≫ p := Over.OverMorphism.ext pullback.condition
      change (z ≫ a) ≫ p = (z ≫ b) ≫ p
      rw [Category.assoc, Category.assoc, e]
    apply Over.OverMorphism.ext
    change (z.left ≫ pullback.fst p.left p.left) ≫ pullback.diagonal p.left = z.left
    apply pullback.hom_ext
    · simp
    · rw [Category.assoc, pullback.diagonal_snd]
      exact congrArg (fun m : ComplexPoint X => m.left) hab
  have ht : IsHomeomorph p.left :=
    isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
      ⟨p.left.continuous,p.left.isClosedMap,p.left.injective,(inferInstance : Surjective p.left).surj⟩
  haveI : IrreducibleSpace X.left := (ht.homeomorph.irreducibleSpace_iff).mpr inferInstance
  haveI : IsIntegral X.left := isIntegral_of_irreducibleSpace_of_isReduced _
  haveI : Stacks.AlgebraicGeometry.IsNormal Y.left :=
    Stacks.EtaleCohomology.isNormal_of_smooth_of_field Y.hom
  haveI : IsIso p.left.c := Stacks.AlgebraicGeometry.isIso_c_of_isBirational_of_isNormal
    p.left (seidelRadicialBirational p)
  haveI : IsIso p.left.base := (TopCat.isIso_iff_isHomeomorph _).mpr ht
  let F := Scheme.forgetToLocallyRingedSpace ⋙ LocallyRingedSpace.forgetToSheafedSpace ⋙
    SheafedSpace.forgetToPresheafedSpace
  haveI : IsIso (F.map p.left) := PresheafedSpace.isIso_of_components p.left.toPshHom
  exact isIso_of_reflects_iso p.left F

/-- A map from a smooth integral variety whose complex points land in the
image of a proper injection on points lifts through that morphism. -/
theorem seidelReducedGraphLift {X Y Z : Over S} [IsIntegral X.left] [Smooth X.hom]
    (f : X ⟶ Z) (i : Y ⟶ Z) [IsProper i.left] (hi : Function.Injective (Point.map i))
    (h : ∀ x, ∃ y, Point.map i y = Point.map f x) :
    ∃ g : X ⟶ Y, g ≫ i = f := by
  let P := pullback f.left i.left
  let a := pullback.fst f.left i.left
  let b := pullback.snd f.left i.left
  let r := Stacks.AlgebraicGeometry.Scheme.reductionι P
  let Q : Over S := Over.mk (a ≫ X.hom)
  let R : Over S := Over.mk (r ≫ Q.hom)
  let j : R ⟶ Q := Over.homMk r
  let p : R ⟶ X := Over.homMk (r ≫ a) (Category.assoc _ _ _)
  have hab : b ≫ Y.hom = a ≫ X.hom := by
    rw [← i.w, ← f.w, ← Category.assoc, ← Category.assoc, ← pullback.condition]
  let q : R ⟶ Y := Over.homMk (r ≫ b) (by rw [Category.assoc,hab]; rfl)
  have he : q ≫ i = p ≫ f := by
    apply Over.OverMorphism.ext
    change (r ≫ b) ≫ i.left = (r ≫ a) ≫ f.left
    rw [Category.assoc, Category.assoc, pullback.condition]
  haveI : IsReduced R.left := Stacks.AlgebraicGeometry.Scheme.isReduced_reduction P
  haveI : IsClosedImmersion r := Stacks.AlgebraicGeometry.Scheme.isClosedImmersion_reductionι P
  haveI : Surjective j.left := ⟨Stacks.AlgebraicGeometry.Scheme.surjective_reductionι P⟩
  have hclosed {A B : Scheme.{0}} (m : A ⟶ B) [IsClosedImmersion m] :
      IsProper m ∧ Mono m :=
    ⟨inferInstance, inferInstance⟩
  haveI : LocallyOfFiniteType j.left := (hclosed r).1.toLocallyOfFiniteType
  haveI : IsProper r := (hclosed r).1
  haveI : Mono r := (hclosed r).2
  haveI : IsProper a := inferInstanceAs (IsProper (pullback.fst f.left i.left))
  haveI : IsProper p.left := inferInstanceAs (IsProper (r ≫ a))
  haveI : IsIso p.left := by
    apply isIsoOfProperBijectiveComplexPoints p
    constructor
    · intro u v huv
      change u ≫ p = v ≫ p at huv
      have hq : u ≫ q = v ≫ q := by
        apply hi
        change (u ≫ q) ≫ i = (v ≫ q) ≫ i
        rw [Category.assoc, Category.assoc, he, ← Category.assoc, ← Category.assoc, huv]
      apply Over.OverMorphism.ext
      apply (cancel_mono r).mp
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc]
        exact congrArg (fun m : ComplexPoint X => m.left) huv
      · rw [Category.assoc, Category.assoc]
        exact congrArg (fun m : ComplexPoint Y => m.left) hq
    · intro x
      obtain ⟨y,hy⟩ := h x
      let l := pullback.lift x.left y.left
        (show x.left ≫ f.left = y.left ≫ i.left from congrArg (fun m : ComplexPoint Z => m.left) hy.symm)
      let z : ComplexPoint Q := Over.homMk l (by
        change l ≫ a ≫ X.hom = _
        rw [← Category.assoc, show l ≫ a = x.left from pullback.lift_fst _ _ _, x.w])
      obtain ⟨u,hu⟩ := exists_complexPoint_lift_of_surjective j z
      refine ⟨u,?_⟩
      apply Over.OverMorphism.ext
      change u.left ≫ r ≫ a = x.left
      rw [← Category.assoc, show u.left ≫ r = l from congrArg (fun m : ComplexPoint Q => m.left) hu]
      exact pullback.lift_fst _ _ _
  haveI : IsIso p := Over.isIso_of_isIso_left p
  exact ⟨inv p ≫ q, by rw [Category.assoc, he, IsIso.inv_hom_id_assoc]⟩

end HodgeAtoms
