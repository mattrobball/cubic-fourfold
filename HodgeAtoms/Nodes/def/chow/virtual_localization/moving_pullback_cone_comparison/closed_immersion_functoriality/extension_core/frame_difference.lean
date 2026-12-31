module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative.api
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.representative_difference

public section
namespace HodgeAtoms.Stack
open CategoryTheory HomologicalComplex
open Stacks.ComplexShape (upIntRelNegOneZero)

/-- On a chart where the derived comparison is invertible, two representatives of the same
conormal arrow differ by a map through the pulled-back differential. -/
theorem coneSpecialization_frameDifference {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] (L : DerivedCategory A ⥤ DerivedCategory B)
    (α : DerivedCategory.Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    {X Y : A} (d : X ⟶ Y) [IsIso (α.app (double d upIntRelNegOneZero))]
    {M : B} {χ : L.obj (DerivedCategory.Q.obj (double d upIntRelNegOneZero)) ⟶
      (DerivedCategory.singleFunctor B (-1)).obj M} {p q : F.obj X ⟶ M}
    (hp : RepresentsInDegree F L α (-1) (double d upIntRelNegOneZero) M χ
      (F.map (doubleXIso₀ d upIntRelNegOneZero).hom ≫ p))
    (hq : RepresentsInDegree F L α (-1) (double d upIntRelNegOneZero) M χ
      (F.map (doubleXIso₀ d upIntRelNegOneZero).hom ≫ q)) :
    ∃ t : F.obj Y ⟶ M, p - q = F.map d ≫ t := by
  let h := upIntRelNegOneZero
  have hn : (-1 : ℤ) ≠ 0 := by decide
  obtain ⟨f, ef, pf⟩ := (representsInDegree_iff ..).mp hp
  obtain ⟨g, eg, qg⟩ := (representsInDegree_iff ..).mp hq
  have e := (cancel_epi (α.app (double d h))).mp (ef.symm.trans eg)
  have eq := (cancel_mono ((DerivedCategory.singleFunctorIsoCompQ B (-1)).inv.app M)).mp e
  let K := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (double d h)
  let a : double (F.map d) h ⟶ K :=
    mkHomFromDouble h hn (F.map (doubleXIso₀ d h).inv) (F.map (doubleXIso₁ d h hn).inv)
      (by
        dsimp only [K, Functor.mapHomologicalComplex_obj_d]
        rw [double_d d h hn, ← F.map_comp, ← F.map_comp]
        simp)
      (by
        intro j _
        dsimp only [K, Functor.mapHomologicalComplex_obj_d]
        rw [double_d_eq_zero₀ d h 0 j hn.symm, F.map_zero, Limits.comp_zero])
  obtain ⟨t, ht⟩ := coneSpecialization_representativeDifference (F.map d) (a ≫ f) (a ≫ g)
    (by rw [Functor.map_comp, Functor.map_comp, eq])
  refine ⟨t, ?_⟩
  simp only [comp_f, a, mkHomFromDouble_f₀, Preadditive.sub_comp, Preadditive.comp_sub,
    Category.assoc, Iso.inv_hom_id_assoc, ← pf, ← qg, ← F.map_comp_assoc,
    Iso.inv_hom_id, F.map_id, Category.id_comp] at ht
  exact ht

end HodgeAtoms.Stack
