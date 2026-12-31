module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

/-- The signed sheaf dual of a two-term complex in degrees `-1, 0` is
isomorphic to the complex in degrees `0, 1` with the transposed differential:
the canonical isomorphism, exposed as data. -/
@[no_expose]
def sheafCochainDualTwoTermIso
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
    (hP : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (P.X i)) :
    let transpose := (pre (P.d (-1) 0)).app (SheafOfModules.unit (ringCatSheaf R))
    (sheafCochainDual R).obj (op P) ≅
      HomologicalComplex.double (c := ComplexShape.up ℤ)
        (i₀ := 0) (i₁ := 1) transpose (by decide) := by
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let D : Aᵒᵖ ⥤ A := (MonoidalClosed.internalHom.flip).obj (SheafOfModules.unit (ringCatSheaf R))
  let : D.PreservesZeroMorphisms :=
    { map_zero := fun X Y => by
        change (MonoidalClosed.pre (0 : Y.unop ⟶ X.unop)).app _ = 0
        apply MonoidalClosed.uncurry_injective
        simp [MonoidalClosed.pre] }
  let K := (D.mapHomologicalComplex (ComplexShape.up ℤ)).obj ((CochainComplex.opEquivalence A).functor.obj (op P))
  let d := (pre (P.d (-1) 0)).app (SheafOfModules.unit (ringCatSheaf R))
  let h01 : (ComplexShape.up ℤ).Rel 0 1 := by decide
  let T := HomologicalComplex.double d h01
  have hK (n : ℤ) (h0 : n ≠ 0) (h1 : n ≠ 1) : IsZero (K.X n) := by
    change IsZero (D.obj (op (P.X (-n))))
    exact D.map_isZero (hP (-n) (by omega) (by omega)).op
  let e (n : ℤ) : K.X n ≅ T.X n := by
    by_cases h0 : n = 0
    · subst n
      exact (HomologicalComplex.doubleXIso₀ d h01).symm
    by_cases h1 : n = 1
    · subst n
      exact (HomologicalComplex.doubleXIso₁ d h01 (by decide)).symm
    exact IsZero.iso (hK n h0 h1) (HomologicalComplex.isZero_double_X d h01 n h0 h1)
  have hmap (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
      K.d i j ≫ (e j).hom = (e i).hom ≫ T.d i j := by
    by_cases hi : i = 0
    · subst i
      have hj : j = 1 := hij.symm
      subst j
      have hd : K.d 0 1 = d := rfl
      change K.d 0 1 ≫ (HomologicalComplex.doubleXIso₁ d h01 (by decide)).inv =
        (HomologicalComplex.doubleXIso₀ d h01).inv ≫ (HomologicalComplex.double d h01).d 0 1
      rw [hd, HomologicalComplex.double_d d h01 (by decide)]
      simp only [Iso.inv_hom_id_assoc]
      rfl
    by_cases h'i : i = 1
    · subst i
      have hj : j = 2 := hij.symm
      subst j
      exact (HomologicalComplex.isZero_double_X d h01 2 (by decide) (by decide)).eq_of_tgt _ _
    exact (hK i hi h'i).eq_of_src _ _
  change CochainComplex.alternatingDifferential K ≅ T
  exact (CochainComplex.alternatingDifferentialIso K).symm ≪≫
    HomologicalComplex.Hom.isoOfComponents e (fun i j hij => (hmap i j hij).symm)

/-- The signed sheaf dual of a two-term complex in degrees `-1, 0` is
isomorphic to the complex in degrees `0, 1` with the transposed differential. -/
@[blueprint "two_term_sheaf_dual"]
theorem sheafCochainDual_twoTerm
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
    (hP : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (P.X i)) :
    let transpose := (pre (P.d (-1) 0)).app (SheafOfModules.unit (ringCatSheaf R))
    Nonempty ((sheafCochainDual R).obj (op P) ≅
      HomologicalComplex.double (c := ComplexShape.up ℤ)
        (i₀ := 0) (i₁ := 1) transpose (by decide)) :=
  ⟨sheafCochainDualTwoTermIso R P hP⟩

end HodgeAtoms
