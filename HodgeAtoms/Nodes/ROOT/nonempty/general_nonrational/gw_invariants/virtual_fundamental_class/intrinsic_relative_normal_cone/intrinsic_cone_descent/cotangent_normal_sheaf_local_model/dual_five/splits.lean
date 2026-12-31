module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.cochain_double_map_f
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.presentation_independence_affine_clause_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual.api
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

public section
open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- A componentwise split sequence of arrows yields a degreewise split
sequence of two-term complexes. -/
theorem cochainDouble_degreewiseSplit {A : Type*} [Category* A] [Abelian A]
    (L : ShortComplex (Arrow A)) (l : (L.map Arrow.leftFunc).Splitting)
    (r : (L.map Arrow.rightFunc).Splitting) :
    letI := cochainDoubleFunctor_additive A
    ∀ i : ℤ, Nonempty (((L.map (cochainDoubleFunctor A (-1))).map
      (HomologicalComplex.eval A (ComplexShape.up ℤ) i)).Splitting) := by
  intro i
  have := cochainDoubleFunctor_additive A
  let D := cochainDoubleFunctor A (-1)
  have rel : (ComplexShape.up ℤ).Rel (-1) (-1 + 1) := rfl
  by_cases h₀ : i = -1
  · subst i
    let e : D ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) (-1) ≅ Arrow.leftFunc :=
      NatIso.ofComponents (fun X => HomologicalComplex.doubleXIso₀ X.hom rel) (by
        intro X Y f
        change ((cochainDoubleFunctor A (-1)).map f).f (-1) ≫ _ = _ ≫ f.left
        rw [cochainDoubleFunctor_map_f0]
        simp)
    exact ⟨l.ofIso (L.mapNatIso e).symm⟩
  by_cases h₁ : i = -1 + 1
  · subst i
    let e : D ⋙ HomologicalComplex.eval A (ComplexShape.up ℤ) (-1 + 1) ≅ Arrow.rightFunc :=
      NatIso.ofComponents (fun X => HomologicalComplex.doubleXIso₁ X.hom rel (by decide)) (by
        intro X Y f
        change ((cochainDoubleFunctor A (-1)).map f).f (-1 + 1) ≫ _ = _ ≫ f.right
        rw [cochainDoubleFunctor_map_f1]
        simp)
    exact ⟨r.ofIso (L.mapNatIso e).symm⟩
  have hz (X : Arrow A) : IsZero ((D.obj X).X i) :=
    HomologicalComplex.isZero_double_X X.hom rel i h₀ h₁
  exact ⟨⟨0, 0, (hz L.X₁).eq_of_src _ _, (hz L.X₃).eq_of_src _ _, (hz L.X₂).eq_of_src _ _⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The signed sheaf dual takes degreewise split sequences of complexes to
short exact sequences in reverse order. -/
theorem sheafCochainDual_split_exact
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    ∀ (L : ShortComplex (CochainComplex A ℤ)),
      (∀ i : ℤ, Nonempty ((L.map (HomologicalComplex.eval A (ComplexShape.up ℤ) i)).Splitting)) →
      ∃ h : (sheafCochainDual R).map L.g.op ≫ (sheafCochainDual R).map L.f.op = 0,
        (ShortComplex.mk _ _ h).ShortExact := by
  intro A L hL
  let dual : Aᵒᵖ ⥤ A := internalHom.flip.obj (𝟙_ A)
  have : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
  have : dual.Additive := by
    constructor
    intro X Y f g
    change (pre (f.unop + g.unop)).app (𝟙_ A) =
      (pre f.unop).app (𝟙_ A) + (pre g.unop).app (𝟙_ A)
    apply uncurry_injective
    simp [uncurry_eq, pre, Preadditive.add_comp, Preadditive.comp_add]
  let e (K : CochainComplex A ℤ) (i : ℤ) :
      ((sheafCochainDual R).obj (op K)).X (-i) ≅ dual.obj (op (K.X i)) :=
    CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) (-i) ≪≫
      (dual.mapIso (eqToIso (congrArg K.X (Int.neg_neg i))).op).symm
  have he {K K' : CochainComplex A ℤ} (f : K ⟶ K') (i : ℤ) :
      ((sheafCochainDual R).map f.op).f (-i) ≫ (e K i).hom =
        (e K' i).hom ≫ dual.map (f.f i).op := sheafCochainDual_map_degree R f i
  have hz : (sheafCochainDual R).map L.g.op ≫ (sheafCochainDual R).map L.f.op = 0 := by
    rw [← Functor.map_comp, ← op_comp, L.zero]
    ext i : 1
    obtain ⟨i, rfl⟩ := neg_surjective i
    apply (cancel_mono (e L.X₁ i).hom).mp
    rw [he, HomologicalComplex.zero_f_apply, HomologicalComplex.zero_f_apply,
      op_zero, Functor.map_zero, comp_zero, zero_comp]
  refine ⟨hz, ?_⟩
  let S := ShortComplex.mk _ _ hz
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  obtain ⟨i, rfl⟩ := neg_surjective i
  let a : S.map (HomologicalComplex.eval A (ComplexShape.up ℤ) (-i)) ≅
      (L.map (HomologicalComplex.eval A (ComplexShape.up ℤ) i)).op.map dual :=
    ShortComplex.isoMk (e L.X₃ i) (e L.X₂ i) (e L.X₁ i) (he L.g i).symm (he L.f i).symm
  exact (((hL i).some.op.map dual).ofIso a.symm).shortExact

end HodgeAtoms.Stack
