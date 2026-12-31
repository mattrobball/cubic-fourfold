module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.universal_stable_marked_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointed_genusZero
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.stable_marking_configuration_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_diagonal.terminal_slice_equivalence
import HodgeAtoms.Nodes.Stack.transport
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.of_is_empty
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.universal_stable_marked_curve.three_le
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.universal_stable_marked_curve.locally_of_finite_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A fibre object isomorphic to the family of a pointed curve has that curve, with its structure
map and markings, as its total space. -/
private lemma curveIso_of_fibreIso {T : Scheme.{u}} {n : ℕ} (P : PointedPrestableFamily T n)
    (hP : GenusZero P.toBase) (y : (markedCurveStack.{u} n).obj ⟨op T⟩)
    (h : Nonempty (y ≅ (ShrinkHoms.functor ((markedCurveFamilies.{u} n).obj ⟨op T⟩)).obj
      ⟨⟨MarkedCurveFamily.ofPointed P⟩, MarkedCurveFamily.ofPointed_genusZero hP⟩)) :
    let C := ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj ⟨op T⟩)).obj y).obj.of
    ∃ e : yoneda.obj P.total ≅ C.space.left.obj,
      e.hom ≫ C.space.hom.hom = yoneda.map P.toBase ∧
        ∀ i : Fin n, yoneda.map (P.marking i) ≫ e.hom = (C.marking i).hom := by
  intro C
  obtain ⟨h⟩ := h
  let D := (markedCurveFamilies.{u} n).obj ⟨op T⟩
  let objFam : D := ⟨⟨MarkedCurveFamily.ofPointed P⟩, MarkedCurveFamily.ofPointed_genusZero hP⟩
  let isoD : objFam ≅ (ShrinkHoms.inverse D).obj y :=
    ((ShrinkHoms.equivalence D).unitIso.app objFam) ≪≫ (ShrinkHoms.inverse D).mapIso h.symm
  let eMCF : MarkedCurveFamily.ofPointed P ≅ C := isoD.hom.hom.iso
  have h1 : eMCF.hom.1.left.hom ≫ eMCF.inv.1.left.hom = 𝟙 _ := by
    have h := congrArg (fun φ : MarkedCurveFamily.ofPointed P ⟶ MarkedCurveFamily.ofPointed P =>
      φ.1.left.hom) eMCF.hom_inv_id
    rw [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] at h
    exact h
  have h2 : eMCF.inv.1.left.hom ≫ eMCF.hom.1.left.hom = 𝟙 _ := by
    have h := congrArg (fun φ : C ⟶ C => φ.1.left.hom) eMCF.inv_hom_id
    rw [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] at h
    exact h
  refine ⟨⟨eMCF.hom.1.left.hom, eMCF.inv.1.left.hom, h1, h2⟩, ?_, fun i => ?_⟩
  · have hw := congrArg InducedCategory.Hom.hom (Over.w eMCF.hom.1)
    exact hw
  · have hw := congrArg InducedCategory.Hom.hom (eMCF.hom.2 i)
    exact hw

/-- A property of the fibre component of a slice point holds when the point is built from a fibre
object with that property. -/
private lemma fibre_of_eq_mk {S T : Scheme.{u}}
    {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{u, u + 1}}
    (z : (totalProj F).Fiber T) (g : T ⟶ S) (y : F.obj ⟨op (Over.mk g)⟩)
    (hz : z = SliceExtension.mk (F := F) g y)
    (P : ∀ g' : T ⟶ S, F.obj ⟨op (Over.mk g')⟩ → Prop) (hP : P g y) :
    P (SliceExtension.g z) ((SliceExtension.base_eq z).symm ▸ z.1.fiber) := by
  subst hz
  exact (congrArg (P (SliceExtension.g (SliceExtension.mk (F := F) g y)))
    (SliceExtension.mk_fiber_cast (F := F) g y)).mpr hP

/-- Representability of the forgetful map in the slice model over `Spec ℤ`, when the number of
markings is at least three. -/
private lemma forgetExtraMarkings_slice (r m : ℕ) (hm : 3 ≤ r + m)
    (M : Over (Spec (CommRingCat.of (ULift.{u} ℤ))))
    (U : universalStableMarkedCurve M (r + m))
    (hG : ∀ T : (Over (Spec (CommRingCat.of (ULift.{u} ℤ))))ᵒᵖ,
      IsGroupoid ((prestableCurveStack r (Spec (CommRingCat.of (ULift.{u} ℤ)))).obj ⟨T⟩))
    (hS : (prestableCurveStack r (Spec (CommRingCat.of (ULift.{u} ℤ)))).IsStack
      (Scheme.fppfTopology.over (Spec (CommRingCat.of (ULift.{u} ℤ)))))
    (q : (schemeStack M.left).toSchPseudofunctor.StrongTrans
      (StackOver.ofSlice (prestableCurveStack r (Spec (CommRingCat.of (ULift.{u} ℤ))))
        hG hS).X.toSchPseudofunctor)
    (y : (markedCurveStack.{u} r).obj ⟨op M.left⟩)
    (hy : Nonempty (y ≅
      (ShrinkHoms.functor ((markedCurveFamilies.{u} r).obj ⟨op M.left⟩)).obj
        ⟨⟨MarkedCurveFamily.ofPointed (U.family.obj.of.obj.curve.reindex (Fin.castAddEmb m))⟩,
          MarkedCurveFamily.ofPointed_genusZero U.family.obj.of.property⟩))
    (hz : (q.app ⟨op M.left⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (M.left ⟶ M.left)) from ⟨⟨𝟙 M.left⟩⟩) =
      SliceExtension.mk (F := prestableCurveStack r (Spec (CommRingCat.of (ULift.{u} ℤ))))
        (specULiftZIsTerminal.from M.left) y) :
    IsRepresentableWith (HoldsViaSome @Smooth) q := by
  let B := StackOver.ofSlice (prestableCurveStack r (Spec (CommRingCat.of (ULift.{u} ℤ)))) hG hS
  let q' : StackInGroupoids.Hom (schemeStack M.left) B.X := q
  have hBase : homOfStrongTrans (q'.vcomp B.toBase) = yoneda.map M.hom := by
    ext T f
    exact specULiftZIsTerminal.hom_ext _ _
  have hLFP : LocallyOfFinitePresentation M.hom :=
    universalStableMarkedCurve_locallyOfFinitePresentation hm U
  have hC := curveIso_of_fibreIso (U.family.obj.of.obj.curve.reindex (Fin.castAddEmb m))
    U.family.obj.of.property y hy
  rw [isRepresentableWith_iff]
  refine ⟨fun b => (schemeStack M.left).isGroupoid b, fun b => B.X.isGroupoid b, fun T t' => ?_⟩
  let z : (totalProj (prestableCurveStack r (Spec (CommRingCat.of (ULift.{u} ℤ))))).Fiber T :=
    (t'.app ⟨op T⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
  obtain ⟨t, ⟨ht⟩, R, hR, -⟩ := stableMarkingConfigurationFibres_single
    (Spec (CommRingCat.of (ULift.{u} ℤ))) r hG hS m hm M q'
    ⟨hLFP, hBase, U, fibre_of_eq_mk (S := Spec (CommRingCat.of (ULift.{u} ℤ)))
      (F := prestableCurveStack r (Spec (CommRingCat.of (ULift.{u} ℤ)))) _
      (specULiftZIsTerminal.from M.left) y hz
      (fun _ y' =>
        let C := ((ShrinkHoms.inverse ((markedCurveFamilies.{u} r).obj ⟨op M.left⟩)).obj y').obj.of
        ∃ e : yoneda.obj U.family.obj.of.obj.curve.total ≅ C.space.left.obj,
          e.hom ≫ C.space.hom.hom = yoneda.map U.family.obj.of.obj.curve.toBase ∧
            ∀ i : Fin r, yoneda.map (U.family.obj.of.obj.curve.marking (Fin.castAdd m i)) ≫ e.hom =
              (C.marking i).hom) hC⟩
    (Over.mk (SliceExtension.g z)) ((SliceExtension.base_eq z).symm ▸ z.1.fiber)
  let qm : (schemeStack M.left).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := q
  let tm : (schemeStack T).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := t
  let σ : tm ≅ t' := (StackInGroupoids.yonedaEquiv T B.X).fullyFaithfulFunctor.preimageIso
    (ht ≪≫ eqToIso (SliceExtension.mk_eta z))
  let R' : SpaceRep qm t' := spaceRep_transport (f := qm) (t := tm)
    (k := 𝟙 B.X.toSchPseudofunctor) (f' := qm) (t' := t')
    (Bicategory.rightUnitor qm) (Bicategory.rightUnitor tm ≪≫ σ)
    (fun _ => Functor.FullyFaithful.id _) R
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).mp hR
  refine ⟨R', (holdsViaSome_iff_exists R'.toBase).mpr ⟨π, ?_⟩⟩
  exact @SmoothOfRelativeDimension.smooth _ _ _ _ hπ

/-- Forgetting the last `m` markings of a universal stable genus-zero `(r + m)`-marked curve
over a `Spec ℤ`-scheme `M` defines a strong transformation `h_M ⟶ markedCurveStack r` that is
representable by algebraic spaces with smooth projections. -/
@[blueprint "forget_extra_markings_representable_smooth"]
theorem forgetExtraMarkings_isRepresentableWith_smooth (r m : ℕ)
    (M : Over (Spec (CommRingCat.of (ULift.{u} ℤ))))
    (U : universalStableMarkedCurve M (r + m))
    (q : (schemeStack M.left).toSchPseudofunctor.StrongTrans (markedCurveStack.{u} r))
    (hq : Nonempty
      ((q.app ⟨op M.left⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (M.left ⟶ M.left)) from ⟨⟨𝟙 M.left⟩⟩) ≅
        (ShrinkHoms.functor ((markedCurveFamilies.{u} r).obj ⟨op M.left⟩)).obj
          ⟨⟨MarkedCurveFamily.ofPointed
              (U.family.obj.of.obj.curve.reindex (Fin.castAddEmb m))⟩,
            MarkedCurveFamily.ofPointed_genusZero U.family.obj.of.property⟩)) :
    IsRepresentableWith (HoldsViaSome @Smooth) q := by
  obtain ⟨hG, hS, -⟩ := diagonalAndMarkedAtlas (Spec (CommRingCat.of (ULift.{u} ℤ))) r
  by_cases hm : 3 ≤ r + m
  · obtain ⟨e, he⟩ := schPseudofunctor_terminalSliceEquivalenceAt specULiftZIsTerminal
      (markedCurveStack.{u} r) hG hS
    refine (representability_for_artin_clauses_transport e M.left q).2.1.mpr ?_
    let x : (markedCurveStack.{u} r).obj ⟨op M.left⟩ := (q.app ⟨op M.left⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (M.left ⟶ M.left)) from ⟨⟨𝟙 M.left⟩⟩)
    have hx := he M.left x
    let q1 : (schemeStack M.left).toSchPseudofunctor ⟶
        (StackOver.ofSlice (prestableCurveStack r (Spec (CommRingCat.of (ULift.{u} ℤ))))
          hG hS).X.toSchPseudofunctor := q ≫ e.hom
    exact forgetExtraMarkings_slice r m hm M U hG hS q1 x hq hx
  · -- With fewer than three markings there is no stable curve, so `M` is empty.
    have : IsEmpty M.left := not_nonempty_iff.mp fun _ =>
      hm (universalStableMarkedCurve_three_le U)
    have := markedCurveStack_isStack.{u} r
    exact isRepresentableWith_smooth_of_isEmpty M.left (markedCurveStack.{u} r)
      (fun b => hG (op (Over.mk (specULiftZIsTerminal.from b)))) q

end HodgeAtoms.Stack
