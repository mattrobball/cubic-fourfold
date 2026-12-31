module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.tautological_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.family_coordinate_to_line
public section
open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Over the stack of three-pointed stable maps of degree zero, a point of the tautological curve
is the same as a point of the projective line, compatibly with morphisms and with pullback; the
marked sections go to zero, one and infinity. -/
theorem exists_point_projectiveLine_of_tautologicalCurve (Y : SmoothProjectiveComplexVariety)
    [(degreeStableMapProperty Y 3 0).IsClosedUnderMapObj] :
    let U := (tautologicalCurve Y 3 0).1
    let M := (degreeStableMapProperty Y 3 0).fullsubcategory.comp catULift.{1}
    let S : Scheme.{0} := Spec (.of ℂ)
    let z : Fin 3 → (S ⟶ projectiveLine ℂ) :=
      ![projectiveLine.polynomialPoint ℂ (RingHom.id ℂ) 0 0,
        projectiveLine.polynomialPoint ℂ (RingHom.id ℂ) 0 1, projectiveLine.infinitySection ℂ]
    ∃ g : ∀ (T : Over S) (_ : U.obj ⟨op T⟩), T.left ⟶ projectiveLine ℂ,
      (∀ T x, g T x ≫ (projectiveLine ℂ ↘ S) = T.hom) ∧
      (∀ T (x y : U.obj ⟨op T⟩), (x ⟶ y) → g T x = g T y) ∧
      (∀ {T T' : Over S} (f : T' ⟶ T) (x : U.obj ⟨op T⟩),
        g T' ((U.map f.op.toLoc).toFunctor.obj x) = f.left ≫ g T x) ∧
      (∀ T (x y : U.obj ⟨op T⟩) (φ ψ : x ⟶ y), φ.fst = ψ.fst → φ = ψ) ∧
      (∀ T (x y : U.obj ⟨op T⟩), g T x = g T y →
        ∀ φ : x.fst ⟶ y.fst, ∃ ψ : x ⟶ y, ψ.fst = φ) ∧
      (∀ T (q : T.left ⟶ projectiveLine ℂ), q ≫ (projectiveLine ℂ ↘ S) = T.hom →
        ∀ ξ : M.obj ⟨op T⟩, ∃ x : U.obj ⟨op T⟩, g T x = q ∧ Nonempty (x.fst ≅ ξ)) ∧
      (∀ (i : Fin 3) T (ξ : M.obj ⟨op T⟩),
        g T (((universalSections Y 3 0 i).app ⟨op T⟩).toFunctor.obj ξ) = T.hom ≫ z i) := by
  intro U M S z
  obtain ⟨s, sBase, sHom, sMap, sInj, sFull, sEss, sMark⟩ := exists_tautologicalCurve_section Y 3 0
  obtain ⟨c, cPull, cHom, cMap, cMark⟩ := exists_coordinate_of_degree_zero_three_pointed Y
  refine ⟨fun T x => s T x ≫ c T x.fst, fun T x => ?_, fun T x y φ => ?_, fun {T T'} f x => ?_,
    sInj, fun T x y h φ => ?_, fun T q hq ξ => ?_, fun i T ξ => ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (s T x ≫ ·) (cPull T x.fst).w).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T.hom) (sBase T x)).trans
        (Category.id_comp _))))
  · exact (congrArg (s T x ≫ ·) (cHom T _ _ φ.fst)).symm.trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c T y.fst) (sHom T x y φ)))
  · exact (congrArg (s T' ((U.map f.op.toLoc).toFunctor.obj x) ≫ ·) (cMap f x.fst)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c T x.fst) (sMap f x)).trans
        (Category.assoc _ _ _)))
  · refine sFull T x y φ ((cPull T y.fst).hom_ext ?_ ?_)
    · exact (Category.assoc _ _ _).trans ((congrArg (s T x ≫ ·) (cHom T _ _ φ)).trans h)
    · exact (Category.assoc _ _ _).trans ((congrArg (s T x ≫ ·)
        φ.down.hom.iso.hom.hom.curve.hom_comp_toBase).trans ((sBase T x).trans (sBase T y).symm))
  · have hq' : q ≫ (projectiveLine ℂ ↘ S) = 𝟙 _ ≫ T.hom := hq.trans (Category.id_comp _).symm
    obtain ⟨x, e, hx⟩ := sEss T ξ ((cPull T ξ).lift q (𝟙 _) hq') ((cPull T ξ).lift_snd _ _ _)
    refine ⟨x, ?_, ⟨e⟩⟩
    exact (congrArg (s T x ≫ ·) (cHom T _ _ e.hom)).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ c T ξ) hx).trans ((cPull T ξ).lift_fst _ _ _)))
  · exact (congrArg (· ≫ c T _) (sMark i T ξ)).trans (cMark T _ i)

end HodgeAtoms.Stack
