module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.pullbackTruncation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.resolution_pullback
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
import StacksFrontier.Cotangent.PolynomialAlgebraSiteNaiveComparison
import TauCeti.Algebra.Homology.DerivedCategory.MappingCone
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four

public section

open CategoryTheory Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- Resolving only the source of a differential leaves every term above degree minus one unchanged. -/
theorem exists_twoTermConeResolution {C : Type*} [Category* C] [Abelian C]
    {M G : C} (d : M ⟶ G) {P : CochainComplex C ℤ}
    (q : P ⟶ (CochainComplex.singleFunctor C 0).obj M) [QuasiIso q] [P.IsStrictlyLE 0] :
    ∃ f : CochainComplex.mappingCone (q ≫ (CochainComplex.singleFunctor C 0).map d) ⟶
        (cochainDoubleFunctor C (-1)).obj (Arrow.mk d), QuasiIso f ∧
        ∀ i : ℤ, -1 < i → IsIso (f.f i) := by
  let g := (CochainComplex.singleFunctor C 0).map d
  let e := (Stacks.CochainComplex.doubleIsoMappingConeSingle d).symm
  let m := CochainComplex.mappingCone.map (q ≫ g) g q (𝟙 _) (Category.comp_id _)
  have : QuasiIso m := CochainComplex.mappingCone.quasiIso_map _ _ _ _ _
  refine ⟨m ≫ e.hom, inferInstanceAs (QuasiIso (m ≫ e.hom)), ?_⟩
  intro i hi
  have : IsIso (q.f (i+1)) := by
    have h₁ := (CochainComplex.isStrictlyLE_iff P 0).mp inferInstance (i+1) (by omega)
    have h₂ := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M (i+1) (by omega)
    exact ⟨⟨0, h₁.eq_of_src _ _, h₂.eq_of_src _ _⟩⟩
  have : IsIso (m.f i) :=
    CochainComplex.mappingCone.isIso_map_f (q ≫ g) g q (𝟙 _) (Category.comp_id _) i (i+1) rfl
  change IsIso (m.f i ≫ e.hom.f i)
  infer_instance

open HomologicalComplex HomologicalComplex.HomologySequence

/-- A quasi-isomorphism that is invertible on the two terms following i
is invertible on the quotient by boundaries at i. -/
theorem isIso_opcyclesMap_of_quasiIsoAbove {C : Type*} [Category* C] [Abelian C]
    {P X : CochainComplex C ℤ} (f : P ⟶ X) [QuasiIso f] (i : ℤ)
    (h : IsIso (f.f (i+1))) (h' : IsIso (f.f (i+2))) :
    IsIso (HomologicalComplex.opcyclesMap f i) := by
  have hc : IsIso (cyclesMap f (i+1)) := by
    refine ShortComplex.isIso_cyclesMap_of_isIso_of_mono'
      ((shortComplexFunctor C (ComplexShape.up ℤ) (i+1)).map f) h ?_
    change Mono (f.f ((ComplexShape.up ℤ).next (i+1)))
    rw [(ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel (i+1) (i+1+1) from rfl)]
    rw [show i+1+1 = i+2 by omega]
    infer_instance
  have hp := composableArrows₃_exact P i (i+1) rfl
  have hx := composableArrows₃_exact X i (i+1) rfl
  have he : Epi (opcyclesMap f i) := by
    refine Abelian.epi_of_epi_of_epi_of_mono
      ((composableArrows₃Functor C i (i+1)).map f) hp hx ?_ ?_ ?_
    · exact inferInstanceAs (Epi (homologyMap f i))
    · exact inferInstanceAs (Epi (cyclesMap f (i+1)))
    · exact inferInstanceAs (Mono (homologyMap f (i+1)))
  have hm : Mono (opcyclesMap f i) := by
    let ψ : ComposableArrows.mk₂ (P.homologyι i) (P.opcyclesToCycles i (i+1)) ⟶
        ComposableArrows.mk₂ (X.homologyι i) (X.opcyclesToCycles i (i+1)) :=
      ComposableArrows.homMk₂ (homologyMap f i) (opcyclesMap f i) (cyclesMap f (i+1))
        (by simp) (by simp)
    exact Abelian.mono_of_mono_of_mono_of_mono ψ (hp.exact 0).exact_toComposableArrows
      (inferInstanceAs (Mono (X.homologyι i))) (inferInstanceAs (Mono (homologyMap f i)))
      (inferInstanceAs (Mono (cyclesMap f (i+1))))
  exact isIso_of_mono_of_epi _
  
/-- The comparison with ordinary pullback of a two-term complex is an isomorphism
in degrees at least minus one when its degree-zero term is flat. -/
theorem isIso_truncGE_twoTermPullback
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (v : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    {M G : SheafOfModules.{w} (ringCatSheaf R)} (d : M ⟶ G)
    [PreservesFiniteLimits (tensorLeft G)] :
    IsIso ((DerivedCategory.TStructure.t.truncGE (-1)).map
      ((Sheaf.ringedToposPullbackCochainComparison R S v).app
        ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d)))) := by
  obtain ⟨P, q, hq, hp, hk, hle⟩ :=
    CochainComplex.exists_quasiIso_isKFlat_sheafOfModules_of_isStrictlyLE
      ((CochainComplex.singleFunctor _ 0).obj M) 0
  obtain ⟨f, hf, ht⟩ := exists_twoTermConeResolution d q
  refine isIso_truncGE_pullbackComparison_of_resolution R S v f (-1)
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ f).mpr hf) ?_ ht
    (isIso_twoTermResolutionPullback R S v P hp G
      (q ≫ (CochainComplex.singleFunctor _ 0).map d))
  intro i hi
  exact isIso_opcyclesMap_of_quasiIsoAbove f i (ht _ (by omega)) (ht _ (by omega))

end HodgeAtoms.Stack
