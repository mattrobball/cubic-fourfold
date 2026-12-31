module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Picard.GaloisDescent.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_curve_degree_eq_euler_char_below_sub
import StacksFrontier.AlgebraicGeometry.Picard.Jacobian.DegreeBaseChange
import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.Product
import StacksFrontier.AlgebraicGeometry.InvertibleTrivialization.Sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pairing_on_curve

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

/-- After base change to an algebraic closure, every degree pairing of an invertible sheaf on
the original proper scheme is represented by an additive map out of the Picard group of the
base change. -/
@[blueprint "base_change_picard_pairing"]
theorem exists_baseChange_picard_pairing
    {K k : Type u} [Field K] [Field k] [IsAlgClosed k] [Algebra K k]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (.of K)) [IsProper f]
    (B : Scheme.{u}) (g : B ⟶ Y) (fB : B ⟶ Spec (.of k))
    (square : IsPullback g fB f (Spec.map (CommRingCat.ofHom (algebraMap K k))))
    [IsProper fB] :
    ∃ φ : Stacks.Picard.ofScheme B →+ (oneCycleGroup Y →+ ℤ),
      ∀ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y,
        ∃ a : Stacks.Picard.ofScheme B, φ a = oneCyclePairing f L := by
  classical
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  let ι : Type u := {x : Y // Order.height x = 1}
  have rep : ∀ x : ι, ∃ (C : Scheme.{u}) (_ : C.Over (Spec (.of K))) (_ : C.IsCurveOver K)
      (i : C ⟶ Y), IsClosedImmersion i ∧ i ≫ f = (C ↘ Spec (.of K)) ∧
        i.base (genericPoint C) = x.1 :=
    fun x => exists_integral_curve_representative f x.1 x.2
  choose C hOver hCurve i hi using rep
  have hdimC : ∀ x : ι, topologicalKrullDim (C x) ≤ 1 := fun x => by
    haveI := hCurve x
    exact (AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one K).le
  have hdim' : ∀ x : ι, topologicalKrullDim
      ↑(CategoryTheory.Limits.pullback ((hOver x).hom)
        (Spec.map (CommRingCat.ofHom (algebraMap K k)))) ≤ 1 := fun x => by
    letI := hOver x
    haveI := hCurve x
    haveI : AlgebraicGeometry.IsProper ((hOver x).hom) := (hCurve x).toIsProper
    rw [Stacks.AlgebraicGeometry.topologicalKrullDim_pullback_spec_algebraMap K k ((hOver x).hom)]
    exact hdimC x
  let hmap : ∀ x : ι, CategoryTheory.Limits.pullback ((hOver x).hom)
        (Spec.map (CommRingCat.ofHom (algebraMap K k))) ⟶ B := fun x =>
    square.lift (CategoryTheory.Limits.pullback.fst ((hOver x).hom)
        (Spec.map (CommRingCat.ofHom (algebraMap K k))) ≫ i x)
      (CategoryTheory.Limits.pullback.snd ((hOver x).hom)
        (Spec.map (CommRingCat.ofHom (algebraMap K k)))) (by
      rw [CategoryTheory.Category.assoc, (hi x).2.1]
      exact CategoryTheory.Limits.pullback.condition)
  let Dx : ∀ x : ι, Stacks.Picard.ofScheme B →+ ℤ := fun x => by
    letI := hOver x
    haveI := hCurve x
    haveI : AlgebraicGeometry.IsProper ((hOver x).hom) := (hCurve x).toIsProper
    exact (Stacks.Picard.ofSchemeDegree k
        (CategoryTheory.Limits.pullback.snd ((hOver x).hom)
          (Spec.map (CommRingCat.ofHom (algebraMap K k)))) (hdim' x)).comp
      (Stacks.Picard.schemePullbackClassHom (hmap x))
  let curveToFree : oneCycleGroup Y →+ FreeAddCommGroup ι :=
    { toFun := fun z => Finsupp.toFreeAddCommGroup ((curveEquivalence Y) z)
      map_zero' := by simp
      map_add' := by intro z w; simp }
  let Φ : Stacks.Picard.ofScheme B →+ (oneCycleGroup Y →+ ℤ) :=
    { toFun := fun a => (FreeAddCommGroup.lift (fun x => Dx x a)).comp curveToFree
      map_zero' := by
        apply AddMonoidHom.ext
        intro z
        show (FreeAddCommGroup.lift (fun x => Dx x 0)) (curveToFree z) = 0
        rw [← FreeAddCommGroup.lift_unique (fun x => Dx x 0) (0 : FreeAddCommGroup ι →+ ℤ)
          (fun x => by simp)]
        simp
      map_add' := by
        intro a b
        apply AddMonoidHom.ext
        intro z
        show (FreeAddCommGroup.lift (fun x => Dx x (a + b))) (curveToFree z) =
          ((FreeAddCommGroup.lift (fun x => Dx x a)).comp curveToFree +
            (FreeAddCommGroup.lift (fun x => Dx x b)).comp curveToFree) z
        simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply]
        rw [← FreeAddCommGroup.lift_unique (fun x => Dx x (a + b))
          (FreeAddCommGroup.lift (fun x => Dx x a) + FreeAddCommGroup.lift (fun x => Dx x b))
          (fun x => by simp [map_add])]
        try simp }
  have hfin_of : ∀ {Z : Scheme.{u}} (M : TauCeti.AlgebraicGeometry.InvertibleSheaf Z),
      Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
        (C := TopologicalSpace.Opens Z) (J := Opens.grothendieckTopology Z)
        M.obj 1 := by
    intro Z M
    have hτ : TauCeti.SheafOfModules.IsInvertible (R := Z.ringCatSheaf) M.obj := M.property
    obtain ⟨q, hq⟩ := hτ.exists_isInvertible
    exact { exists_isFiniteLocallyFreeOfRankData := ⟨q, hq.isLocallyFreeData, fun i => by
        haveI : Subsingleton (q.generators i).I := hq.basisSubsingleton i
        exact ⟨⟨fun _ => 0, fun _ => Classical.choice (hq.basisNonempty i),
          fun a => Subsingleton.elim _ _, fun b => Subsingleton.elim _ _⟩⟩⟩ }
  refine ⟨Φ, fun L0 => ?_⟩
  have hL0 : Stacks.SheafOfModules.IsInvertible Y.presheaf
      (Stacks.RingedSpace.structureIsSheaf Y.toRingedSpace) L0.obj :=
    (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one Y L0.obj).mpr
      (hfin_of L0)
  let aL : Stacks.Picard.ofScheme B := Stacks.Picard.schemePullbackClass g
    (Stacks.SheafOfModules.picardClass Y.presheaf
      (Stacks.RingedSpace.structureIsSheaf Y.toRingedSpace) L0.obj hL0)
  refine ⟨aL, ?_⟩
  apply (oneCyclePairing_basis_and_unique f L0).2
  intro x
  haveI := hCurve x
  letI := hOver x
  haveI : AlgebraicGeometry.IsProper ((hOver x).hom) := (hCurve x).toIsProper
  haveI : AlgebraicGeometry.IsProper (CategoryTheory.Limits.pullback.snd ((hOver x).hom)
      (Spec.map (CommRingCat.ofHom (algebraMap K k)))) := inferInstance
  have hΦsingle : Φ aL ((curveEquivalence Y).symm (Finsupp.single x 1)) = Dx x aL := by
    show (FreeAddCommGroup.lift (fun x => Dx x aL))
        (Finsupp.toFreeAddCommGroup ((curveEquivalence Y)
          ((curveEquivalence Y).symm (Finsupp.single x 1)))) = Dx x aL
    rw [LinearEquiv.apply_symm_apply]
    simp
  have hgeom : Dx x aL =
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (i x)).obj L0).eulerDegree K := by
    have hM : Stacks.SheafOfModules.IsInvertible (C x).presheaf
        (Stacks.RingedSpace.structureIsSheaf (C x).toRingedSpace)
        (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (i x)).obj L0).obj) :=
      (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one
        (C x) _).mpr (hfin_of _)
    haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible (C x).presheaf
        (C x).ringCatSheaf.property
        (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (i x)).obj L0).obj) :=
      (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one
        (C x) _).mpr (hfin_of _)
    have hfact : hmap x ≫ g = CategoryTheory.Limits.pullback.fst ((hOver x).hom)
        (Spec.map (CommRingCat.ofHom (algebraMap K k))) ≫ i x := square.lift_fst _ _ _
    have hclass : Stacks.Picard.schemePullbackClass (i x)
        (Stacks.SheafOfModules.picardClass Y.presheaf
          (Stacks.RingedSpace.structureIsSheaf Y.toRingedSpace) L0.obj hL0) =
        Stacks.SheafOfModules.picardClass (C x).presheaf
          (Stacks.RingedSpace.structureIsSheaf (C x).toRingedSpace)
          (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (i x)).obj L0).obj) hM :=
      Stacks.Picard.pullbackClass_classOf (i x).toLRSHom.toShHom L0.obj hL0
    calc Dx x aL = Stacks.Picard.ofSchemeDegree k
          (CategoryTheory.Limits.pullback.snd ((hOver x).hom)
            (Spec.map (CommRingCat.ofHom (algebraMap K k)))) (hdim' x)
          (Stacks.Picard.schemePullbackClass (hmap x) (Stacks.Picard.schemePullbackClass g
            (Stacks.SheafOfModules.picardClass Y.presheaf
              (Stacks.RingedSpace.structureIsSheaf Y.toRingedSpace) L0.obj hL0))) := rfl
      _ = Stacks.Picard.ofSchemeDegree k
          (CategoryTheory.Limits.pullback.snd ((hOver x).hom)
            (Spec.map (CommRingCat.ofHom (algebraMap K k)))) (hdim' x)
          (Stacks.Picard.schemePullbackClass (hmap x ≫ g)
            (Stacks.SheafOfModules.picardClass Y.presheaf
              (Stacks.RingedSpace.structureIsSheaf Y.toRingedSpace) L0.obj hL0)) := by
        rw [Stacks.Picard.schemePullbackClass_comp]
      _ = Stacks.Picard.ofSchemeDegree k
          (CategoryTheory.Limits.pullback.snd ((hOver x).hom)
            (Spec.map (CommRingCat.ofHom (algebraMap K k)))) (hdim' x)
          (Stacks.Picard.schemePullbackClass
            (CategoryTheory.Limits.pullback.fst ((hOver x).hom)
              (Spec.map (CommRingCat.ofHom (algebraMap K k))))
            (Stacks.Picard.schemePullbackClass (i x)
              (Stacks.SheafOfModules.picardClass Y.presheaf
                (Stacks.RingedSpace.structureIsSheaf Y.toRingedSpace) L0.obj hL0))) := by
        rw [hfact, Stacks.Picard.schemePullbackClass_comp]
      _ = Stacks.Picard.ofSchemeDegree K ((hOver x).hom) (hdimC x)
          (Stacks.Picard.schemePullbackClass (i x)
            (Stacks.SheafOfModules.picardClass Y.presheaf
              (Stacks.RingedSpace.structureIsSheaf Y.toRingedSpace) L0.obj hL0)) :=
        Stacks.Picard.ofSchemeDegree_schemePullbackClass_of_isPullback K k
          (CategoryTheory.Limits.pullback.fst ((hOver x).hom)
            (Spec.map (CommRingCat.ofHom (algebraMap K k))))
          (CategoryTheory.Limits.pullback.snd ((hOver x).hom)
            (Spec.map (CommRingCat.ofHom (algebraMap K k))))
          ((hOver x).hom) (IsPullback.of_hasPullback _ _) (hdimC x) (hdim' x) _
      _ = Stacks.AlgebraicGeometry.invertibleCurveDegree K ((hOver x).hom) (hdimC x)
          (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (i x)).obj L0).obj) := by
        rw [hclass, Stacks.Picard.ofSchemeDegree_picardClass]
      _ = Scheme.Modules.eulerCharBelow K (C x)
          (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (i x)).obj L0).obj) 2 -
          Scheme.Modules.eulerCharBelow K (C x) (SheafOfModules.unit (C x).ringCatSheaf) 2 :=
        invertibleCurveDegree_eq_eulerCharBelow_sub (hdimC x) _
      _ = ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (i x)).obj L0).eulerDegree K :=
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_eq_sub_unit K _).symm
  have hsingle_our := @oneCyclePairing_single_eq_eulerDegree K _ Y f _ L0 x.1 x.2 (C x)
    (hOver x) (hCurve x) (i x) (hi x).1 (hi x).2.1 (hi x).2.2
  let Ccl : Scheme.{u} := Classical.choose (exists_integral_curve_representative f x.1 x.2)
  letI : Ccl.Over (Spec (.of K)) :=
    Classical.choose (Classical.choose_spec (exists_integral_curve_representative f x.1 x.2))
  let icl : Ccl ⟶ Y := Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_integral_curve_representative f x.1 x.2))))
  have hcl := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_integral_curve_representative f x.1 x.2))))
  have hsingle_cl := @oneCyclePairing_single_eq_eulerDegree K _ Y f _ L0 x.1 x.2 Ccl
    (Classical.choose (Classical.choose_spec (exists_integral_curve_representative f x.1 x.2)))
    (Classical.choose (Classical.choose_spec (Classical.choose_spec
      (exists_integral_curve_representative f x.1 x.2))))
    icl hcl.1 hcl.2.1 hcl.2.2
  calc Φ aL ((curveEquivalence Y).symm (Finsupp.single x 1)) = Dx x aL := hΦsingle
    _ = ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (i x)).obj L0).eulerDegree K := hgeom
    _ = oneCyclePairing f L0 ((curveEquivalence Y).symm (Finsupp.single x 1)) := hsingle_our.symm
    _ = ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback icl).obj L0).eulerDegree K :=
      hsingle_cl

end HodgeAtoms.BlowupCoefficientRings
