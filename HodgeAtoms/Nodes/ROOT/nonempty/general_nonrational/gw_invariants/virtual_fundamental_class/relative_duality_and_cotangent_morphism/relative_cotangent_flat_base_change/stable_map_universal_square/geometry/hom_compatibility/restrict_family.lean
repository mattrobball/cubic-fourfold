module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.map_on_family

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The base change of `d` along a composite is the base change of its base change. -/
theorem isPullback_symmetry_comp {C : Type*} [Category* C] [HasPullbacks C] {Z T W W' : C}
    (d : Z ⟶ T) (a : W ⟶ T) (ψ : W' ⟶ W) (a' : W' ⟶ T) (ha : ψ ≫ a = a')
    (D : pullback a' d ⟶ pullback a d) (h₁ : D ≫ pullback.fst a d = pullback.fst a' d ≫ ψ)
    (h₂ : D ≫ pullback.snd a d = pullback.snd a' d) :
    IsPullback ((pullbackSymmetry a' d).inv ≫ D ≫ (pullbackSymmetry a d).hom)
      (pullback.snd d a') (pullback.snd d a) ψ := by
  subst ha
  refine IsPullback.of_right (h₁₂ := pullback.fst d a) (h₂₂ := a) (v₁₃ := d) ?_ ?_
    (IsPullback.of_hasPullback d a)
  · have h : ((pullbackSymmetry (ψ ≫ a) d).inv ≫ D ≫ (pullbackSymmetry a d).hom) ≫
        pullback.fst d a = pullback.fst d (ψ ≫ a) := by
      simp only [Category.assoc, pullbackSymmetry_hom_comp_fst, h₂,
        pullbackSymmetry_inv_comp_snd]
    rw [h]
    exact IsPullback.of_hasPullback d (ψ ≫ a)
  · simp only [Category.assoc, pullbackSymmetry_hom_comp_snd, h₁,
      pullbackSymmetry_inv_comp_fst_assoc]

variable {n : ℕ} {T : Scheme.{0}} (X : MarkedCurveSections.Family n T)

/-- The markings of the restriction of a family along `a`, projected to the total space of the
family. -/
theorem restrict_marking_fst {W : Scheme.{0}} (a : W ⟶ T) (i : Fin n) :
    ((MarkedCurveSections.familyOf (((markedCurveStack.{0} n).map a.op.toLoc).toFunctor.obj
        X)).marking i).hom ≫
      pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom (yoneda.map a) =
      yoneda.map a ≫ ((MarkedCurveSections.familyOf X).marking i).hom :=
  pullback.lift_fst _ _ _

/-- The map from the total space of the restriction of a family along a composite to the total space
of its restriction along the second map is cartesian and carries markings to markings. -/
theorem restrict_total_isPullback {W W' : Scheme.{0}} (ψ : W' ⟶ W) (a : W ⟶ T) (a' : W' ⟶ T)
    (ha : ψ ≫ a = a')
    (D : pullback (yoneda.map a') (MarkedCurveSections.familyOf X).space.hom.hom ⟶
      pullback (yoneda.map a) (MarkedCurveSections.familyOf X).space.hom.hom)
    (h₁ : D ≫ pullback.fst _ _ = pullback.fst _ _ ≫ yoneda.map ψ)
    (h₂ : D ≫ pullback.snd _ _ = pullback.snd _ _) :
    ∃ E : (MarkedCurveSections.familyOf (((markedCurveStack.{0} n).map a'.op.toLoc).toFunctor.obj
          X)).space.left.obj ⟶
        (MarkedCurveSections.familyOf (((markedCurveStack.{0} n).map a.op.toLoc).toFunctor.obj
          X)).space.left.obj,
      E = (pullbackSymmetry (yoneda.map a') (MarkedCurveSections.familyOf X).space.hom.hom).inv ≫
        D ≫ (pullbackSymmetry (yoneda.map a) (MarkedCurveSections.familyOf X).space.hom.hom).hom ∧
      IsPullback E
        (MarkedCurveSections.familyOf (((markedCurveStack.{0} n).map a'.op.toLoc).toFunctor.obj
          X)).space.hom.hom
        (MarkedCurveSections.familyOf (((markedCurveStack.{0} n).map a.op.toLoc).toFunctor.obj
          X)).space.hom.hom (yoneda.map ψ) ∧
      ∀ i, ((MarkedCurveSections.familyOf (((markedCurveStack.{0} n).map
          a'.op.toLoc).toFunctor.obj X)).marking i).hom ≫ E =
        yoneda.map ψ ≫ ((MarkedCurveSections.familyOf (((markedCurveStack.{0} n).map
          a.op.toLoc).toFunctor.obj X)).marking i).hom := by
  have hya : yoneda.map ψ ≫ yoneda.map a = yoneda.map a' := by rw [← Functor.map_comp, ha]
  have hP := isPullback_symmetry_comp (MarkedCurveSections.familyOf X).space.hom.hom
    (yoneda.map a) (yoneda.map ψ) (yoneda.map a') hya D h₁ h₂
  refine ⟨_, rfl, hP, fun i => ?_⟩
  have hfst : ((pullbackSymmetry (yoneda.map a')
        (MarkedCurveSections.familyOf X).space.hom.hom).inv ≫ D ≫
      (pullbackSymmetry (yoneda.map a) (MarkedCurveSections.familyOf X).space.hom.hom).hom) ≫
        pullback.fst _ _ = pullback.fst _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (D ≫ ·) (pullbackSymmetry_hom_comp_fst _ _)).trans h₂))).trans
        (pullbackSymmetry_inv_comp_snd _ _))
  apply pullback.hom_ext
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hfst).trans
      ((restrict_marking_fst X a' i).trans ?_))
    refine (congrArg (· ≫ _) hya.symm).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (yoneda.map ψ ≫ ·) (restrict_marking_fst X a i).symm).trans
      (Category.assoc _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hP.w).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ yoneda.map ψ)
      (congrArg (·.hom) ((MarkedCurveSections.familyOf (((markedCurveStack.{0} n).map
        a'.op.toLoc).toFunctor.obj X)).marking_comp_hom i))).trans ?_)
    refine (Category.id_comp _).trans ((Category.comp_id _).symm.trans ?_)
    exact (congrArg (yoneda.map ψ ≫ ·) (congrArg (·.hom) ((MarkedCurveSections.familyOf
      (((markedCurveStack.{0} n).map a.op.toLoc).toFunctor.obj X)).marking_comp_hom i))).symm.trans
        (Category.assoc _ _ _).symm

/-- Étale-locally on `W`, the restriction of a family along `a : W ⟶ T` is a pointed prestable
family of schemes. -/
theorem exists_etaleCover_restrict_scheme {W : Scheme.{0}} (a : W ⟶ T) :
    ∃ 𝒰 : Scheme.Cover.{0} Scheme.etalePrecoverage W, ∀ i : 𝒰.I₀,
      ∃ (C : PointedPrestableFamily (𝒰.X i) n)
        (e : yoneda.obj C.total ≅ (MarkedCurveSections.familyOf (((markedCurveStack.{0} n).map
          (𝒰.f i ≫ a).op.toLoc).toFunctor.obj X)).space.left.obj),
        e.hom ≫ (MarkedCurveSections.familyOf (((markedCurveStack.{0} n).map
          (𝒰.f i ≫ a).op.toLoc).toFunctor.obj X)).space.hom.hom = yoneda.map C.toBase ∧
        ∀ j, yoneda.map (C.marking j) ≫ e.hom = ((MarkedCurveSections.familyOf
          (((markedCurveStack.{0} n).map (𝒰.f i ≫ a).op.toLoc).toFunctor.obj X)).marking j).hom := by
  let A : MarkedCurveSections.Family n W := ((markedCurveStack.{0} n).map a.op.toLoc).toFunctor.obj X
  obtain ⟨𝒰, h𝒰⟩ := (MarkedCurveSections.familyOf A).etaleLocally
  refine ⟨𝒰, fun i => ?_⟩
  obtain ⟨C, e, h1, h2⟩ := h𝒰 i
  let A' : MarkedCurveSections.Family n (𝒰.X i) :=
    ((markedCurveStack.{0} n).map (𝒰.f i).op.toLoc).toFunctor.obj A
  let e' : yoneda.obj C.total ≅ (MarkedCurveSections.familyOf A').space.left.obj := e.symm
  have h1' : e'.hom ≫ (MarkedCurveSections.familyOf A').space.hom.hom = yoneda.map C.toBase :=
    (Iso.inv_comp_eq e).2 h1.symm
  have h2' : ∀ j, yoneda.map (C.marking j) ≫ e'.hom =
      ((MarkedCurveSections.familyOf A').marking j).hom := by
    intro j
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((h2 j).trans (restrict_marking_fst A (𝒰.f i) j).symm)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1').trans ?_)
      refine (yoneda.map_comp _ _).symm.trans ((congrArg yoneda.map (C.marking_comp_toBase j)).trans ?_)
      exact (yoneda.map_id _).trans
        (congrArg (·.hom) ((MarkedCurveSections.familyOf A').marking_comp_hom j)).symm
  obtain ⟨φ, -, hb, hm⟩ := exists_total_iso_of_familyHom
    (((markedCurveStack.{0} n).mapComp' a.op.toLoc (𝒰.f i).op.toLoc (𝒰.f i ≫ a).op.toLoc
      rfl).hom.toNatTrans.app X)
  exact ⟨C, e' ≪≫ φ.symm, (Category.assoc _ _ _).trans ((congrArg (e'.hom ≫ ·)
      ((Iso.inv_comp_eq φ).2 hb.symm)).trans h1'), fun j => (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ φ.inv) (h2' j)).trans ((Iso.comp_inv_eq φ).2 (hm j).symm))⟩

end HodgeAtoms.Stack
