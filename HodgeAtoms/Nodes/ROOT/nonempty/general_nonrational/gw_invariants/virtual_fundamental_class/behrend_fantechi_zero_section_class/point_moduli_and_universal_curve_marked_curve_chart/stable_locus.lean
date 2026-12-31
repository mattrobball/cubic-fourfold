module
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_stable_family»
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_marked_curve_chart.stable_family_iso
public section
open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms.Stack
universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The structure map of a terminal object over a presheaf is an isomorphism. -/
theorem isIso_hom_of_isTerminal_over {C : Type*} [Category* C] {S : C} {P : Over S}
    (hP : IsTerminal P) : IsIso P.hom := by
  let e := hP.uniqueUpToIso Over.mkIdTerminal
  have h : P.hom = ((Over.forget S).mapIso e).hom :=
    ((Over.w e.hom).symm).trans (Category.comp_id _)
  rw [h]
  infer_instance

/-- An open subspace of the empty product of curves over `T` which parametrizes stable markings of
a family is the open locus of `T` where the family is stable. -/
theorem stableLocus_of_isTerminal {T : Scheme.{u}} {r : ℕ} {C : MarkedCurveFamily T r}
    {X : SchemePresheaf.{u}} {p : X ⟶ yoneda.obj T} {P : Over (yoneda.obj T)} (hP : IsTerminal P)
    {k : X ⟶ P.left} (hk : k ≫ P.hom = p) (hko : (MorphismProperty.presheaf @IsOpenImmersion) k)
    (h : ∀ (V : Over T) (v : (Over.post yoneda).obj V ⟶ P),
      (∃ z : yoneda.obj V.left ⟶ X, z ≫ k = v.left) ↔
        ∃ (E : MarkedCurveFamily V.left r) (e : E.space ≅ (C.pullback V.hom).space),
          E.IsStable ∧ ∀ i, E.marking i ≫ e.hom.left = (C.pullback V.hom).marking i) :
    (MorphismProperty.presheaf @IsOpenImmersion) p ∧
      ∀ V : Over T, (∃ z : yoneda.obj V.left ⟶ X, z ≫ p = yoneda.map V.hom) ↔
        (C.pullback V.hom).IsStable := by
  have := isIso_hom_of_isTerminal_over hP
  constructor
  · have hres : (MorphismProperty.presheaf @IsOpenImmersion.{u}).RespectsIso := inferInstance
    rw [← hk]
    exact (MorphismProperty.cancel_right_of_respectsIso
      (P := MorphismProperty.presheaf @IsOpenImmersion.{u}) k P.hom).mpr hko
  · intro V
    let v : (Over.post yoneda).obj V ⟶ P := hP.from _
    have hv : v.left ≫ P.hom = yoneda.map V.hom := Over.w v
    have h1 : (∃ z : yoneda.obj V.left ⟶ X, z ≫ p = yoneda.map V.hom) ↔
        ∃ z : yoneda.obj V.left ⟶ X, z ≫ k = v.left := by
      refine exists_congr fun z => ?_
      rw [← hk, ← hv, ← Category.assoc]
      exact cancel_mono P.hom
    rw [h1, h V v]
    constructor
    · rintro ⟨E, e, hE, hm⟩
      exact MarkedCurveFamily.isStable_of_space_iso e hm hE
    · intro hC
      exact ⟨C.pullback V.hom, Iso.refl _, hC, fun i => Category.comp_id _⟩

/-- A section of the space representing `F ×_G T`, for `F` the stack of a scheme `M`, gives a
morphism `T ⟶ M` whose image is isomorphic to the given object over `T`. -/
theorem exists_iso_of_spaceRep_section {G : SchPseudofunctor.{u}} {M T : Scheme.{u}}
    {q : (schemeStack M).toSchPseudofunctor.StrongTrans G}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep q t)
    (h : ∃ z : yoneda.obj T ⟶ R.space, z ≫ R.toBase = yoneda.map (𝟙 T)) :
    ∃ f : T ⟶ M, Nonempty
      ((q.app ⟨op T⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ M)) from ⟨⟨f⟩⟩) ≅
        (t.app ⟨op T⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) := by
  obtain ⟨z, hz⟩ := h
  let c := (R.equiv (op T)).obj
    (show ULift.{u + 1} (Discrete (R.space.obj (op T))) from ⟨⟨z.app (op T) (𝟙 T)⟩⟩)
  have h1 : (show ULift.{u + 1} (Discrete (T ⟶ T)) from c.snd).down.as = 𝟙 T :=
    (congrArg (fun k => k.app (op T) (𝟙 T)) hz).trans (by simp)
  have h2 : c.snd = (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) :=
    ULift.ext (Discrete.ext h1)
  exact ⟨(show ULift.{u + 1} (Discrete (T ⟶ M)) from c.fst).down.as,
    ⟨c.iso ≪≫ eqToIso (congrArg (t.app ⟨op T⟩).toFunctor.obj h2)⟩⟩

end HodgeAtoms.Stack
