module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isConormalTransitivityComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isConormalTransitivityComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isTwoTermConormalTriangleWith.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.conormalTruncation.api
import StacksFrontier.Algebra.Homology.DerivedCategory.HomEqualDegree
import StacksFrontier.AlgebraicGeometry.Duality.KoszulHighDegreeOrthogonality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isSignedTwoTermDualMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isSignedTwoTermDualMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.chart.change_of_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.chart.signed_map.api
import StacksFrontier.AlgebraicGeometry.Duality.KoszulGeneration.TruncationCriterion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.cochain_double_map_f
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isGoodTruncationComparison

/-!
# Derived comparisons for a normal chart

The cotangent boundary determines the conormal comparison on the lower
truncation. On the dual side, the signed evaluation and restriction
determine the roof of two-term complexes after truncation to degrees
zero and one.
-/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Pretriangulated Opposite MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open DerivedCategory (homologyFunctor)
open Stacks.DerivedTruncation

namespace HodgeAtoms.Stack

universe w

/-- It suffices to identify the boundary of the transitivity triangle on
degree minus one cohomology. The resulting comparison with the conormal
complex realizes the truncation of the chart cotangent complex. -/
theorem exists_conormal_iso_of_boundary {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory.{w} E] {M G : E} (d : M ⟶ G)
    {LU LPpull LUtoSource LUP : DerivedCategory.{w} E}
    (etaleIso : LU ≅ LUtoSource) (ambientMap : LPpull ⟶ LUtoSource)
    (immersionMap : LUtoSource ⟶ LUP)
    (smoothIso : LPpull ≅ (DerivedCategory.singleFunctor E 0).obj G)
    (conormalTruncIso : (DerivedCategory.TStructure.t.truncGE (-1)).obj LUP ≅
      ((DerivedCategory.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧)
    (δ : LUP ⟶ LPpull⟦(1 : ℤ)⟧)
    (ht : Triangle.mk ambientMap immersionMap δ ∈ distTriang (DerivedCategory.{w} E))
    (hb : (homologyFunctor E (-1)).map δ = (homologyFunctor E (-1)).map
      ((DerivedCategory.TStructure.t.truncGEπ (-1)).app LUP ≫ conormalTruncIso.hom ≫
       ((DerivedCategory.singleFunctor E 0).map d)⟦(1 : ℤ)⟧' ≫ smoothIso.inv⟦(1 : ℤ)⟧')) :
    ∃ e : (DerivedCategory.TStructure.t.truncGE (-1)).obj LU ≅
        DerivedCategory.Q.obj ((cochainDoubleFunctor E (-1)).obj (Arrow.mk d)),
      isConormalTransitivityComparison d etaleIso ambientMap immersionMap smoothIso
        conormalTruncIso ((DerivedCategory.TStructure.t.truncGEπ (-1)).app LU ≫ e.hom) := by
  have hm := DerivedCategory.TStructure.t.isLE_shift
    ((DerivedCategory.singleFunctor E 0).obj M) 0 1 (-1) (by decide)
  have hc := DerivedCategory.TStructure.t.isLE_of_iso conormalTruncIso.symm (-1)
  have hl : LUP.IsLE (-1) := by
    apply (DerivedCategory.isLE_iff _ _).2
    intro i hi
    have := Stacks.DerivedTruncation.isIso_homologyMap_truncGEπ LUP (-1) i hi.le
    exact ((DerivedCategory.isLE_iff _ _).1 hc i hi).of_iso
      (asIso ((homologyFunctor E i).map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app LUP)))
  have hg := DerivedCategory.TStructure.t.isGE_of_iso smoothIso.symm 0
  have hp := DerivedCategory.TStructure.t.isGE_shift LPpull 0 1 (-1) (by decide)
  have heq := Stacks.DerivedCategory.eq_of_isLE_of_isGE_of_homologyFunctor_map_eq (-1) δ _ hb
  rw [heq] at ht
  obtain ⟨ι, π, hT⟩ := exists_isTwoTermConormalTriangleWith d
  obtain ⟨μ, hμ⟩ := exists_conormalMap_of_distinguished d etaleIso ambientMap immersionMap
    smoothIso conormalTruncIso ι π hT ht
  obtain ⟨e, he⟩ := hμ.exists_truncation_iso
  exact ⟨e, he ▸ hμ⟩

section

variable {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory.{w} E]

/-- A map is invertible after truncation to an interval exactly when it
is invertible on cohomology in the interval. -/
theorem isIso_interval_map_iff {X Y : DerivedCategory.{w} E} (f : X ⟶ Y) (a b : ℤ) :
    let t := DerivedCategory.TStructure.t (C := E)
    IsIso ((t.truncGE a ⋙ t.truncLE b).map f) ↔
      ∀ i : ℤ, a ≤ i → i ≤ b → IsIso ((homologyFunctor E i).map f) := by
  intro t
  change IsIso ((t.truncLE b).map ((t.truncGE a).map f)) ↔ _
  rw [isIso_truncLE_map_iff_forall_isIso_homologyMap]
  have sq (i : ℤ) :
      (homologyFunctor E i).map f ≫ (homologyFunctor E i).map ((t.truncGEπ a).app Y) =
        (homologyFunctor E i).map ((t.truncGEπ a).app X) ≫
          (homologyFunctor E i).map ((t.truncGE a).map f) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (homologyFunctor E i).map ((t.truncGEπ a).naturality f)
  constructor
  · intro h i ha hb
    have := isIso_homologyMap_truncGEπ X a i ha
    have := isIso_homologyMap_truncGEπ Y a i ha
    have := h i hb
    exact IsIso.of_isIso_fac_right (sq i)
  · intro h i hb
    by_cases ha : a ≤ i
    · have := isIso_homologyMap_truncGEπ X a i ha
      have := isIso_homologyMap_truncGEπ Y a i ha
      have := h i ha hb
      exact IsIso.of_isIso_fac_left (sq i).symm
    · exact (DerivedCategory.isZero_of_isGE _ a i (by omega)).isIso
        (DerivedCategory.isZero_of_isGE _ a i (by omega)) _

/-- The double in degrees zero and one is canonically isomorphic to its
interval truncation with the required projection equation. -/
theorem double_interval_iso (d : Arrow E) :
    let P := (cochainDoubleFunctor E 0).obj d
    let X := DerivedCategory.Q.obj P
    let t := DerivedCategory.TStructure.t (C := E)
    ∃ δ : X ≅ (t.truncGE 0 ⋙ t.truncLE 1).obj X,
      δ.hom ≫ (t.truncLEι 1).app ((t.truncGE 0).obj X) = (t.truncGEπ 0).app X := by
  intro P X t
  have hge : P.IsStrictlyGE 0 := (CochainComplex.isStrictlyGE_iff P 0).2 fun i hi =>
    HomologicalComplex.isZero_double_X d.hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl)
      i (by omega) (by omega)
  have hle : P.IsStrictlyLE 1 := (CochainComplex.isStrictlyLE_iff P 1).2 fun i hi =>
    HomologicalComplex.isZero_double_X d.hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl)
      i (by omega) (by omega)
  have hg : X.IsGE 0 := (DerivedCategory.isGE_Q_obj_iff P 0).2 (by infer_instance)
  have hl : X.IsLE 1 := (DerivedCategory.isLE_Q_obj_iff P 1).2 (by infer_instance)
  have hp := (t.isGE_iff_isIso_truncGEπ_app 0 X).mp hg
  have he := t.isLE_of_iso (X := X) (asIso ((t.truncGEπ 0).app X)) 1
  have hi := (t.isLE_iff_isIso_truncLEι_app 1 _).mp he
  refine ⟨asIso ((t.truncGEπ 0).app X) ≪≫
    (asIso ((t.truncLEι 1).app ((t.truncGE 0).obj X))).symm, ?_⟩
  simp

end

set_option backward.isDefEq.respectTransparency false in
/-- The two-term dual data and pullback counit give a signed dual map
before making any assumptions on its cohomology. -/
theorem exists_signed_dual_map
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (vU : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
    {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (dFl : M ⟶ G) :
    let EtU := SheafOfModules.{w} (ringCatSheaf (R.over U))
    let FlU := SheafOfModules.{w} (ringCatSheaf (T.over V))
    let dEt := (Sheaf.moduleDirectImage vU).map dFl
    let conormal := DerivedCategory.Q.obj ((cochainDoubleFunctor EtU (-1)).obj (Arrow.mk dEt))
    let dualArrow := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ FlU)).map dFl.op)
    let dual := DerivedCategory.Q.obj ((cochainDoubleFunctor FlU 0).obj dualArrow)
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let RHom : (DerivedCategory.{w} FlU)ᵒᵖ ⥤ DerivedCategory.{w} FlU :=
      (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let Dslice : (DerivedCategory.{w} EtU)ᵒᵖ ⥤ DerivedCategory.{w} FlU :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vU).op ⋙ RHom
    ∃ θ : dual ⟶ Dslice.obj (op conormal), isSignedTwoTermDualMap U V R T vU dFl θ := by
  intro EtU FlU dEt conormal dualArrow dual RHom Dslice
  have := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (R.over U) (T.over V) vU).choose
  obtain ⟨Ξ⟩ := nonempty_twoTermDualData (T.over V) (R.over U) vU dFl
  exact ⟨_, isSignedTwoTermDualMap_of_data U V R T vU dFl Ξ _ rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- A signed dual map invertible on cohomology in degrees zero and one
induces the signed dual comparison with exactly that truncated map. -/
theorem isSignedTwoTermDualMap.exists_comparison
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (vU : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
    {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (dFl : M ⟶ G) :
    let EtU := SheafOfModules.{w} (ringCatSheaf (R.over U))
    let FlU := SheafOfModules.{w} (ringCatSheaf (T.over V))
    let tFl := DerivedCategory.TStructure.t (C := FlU)
    let truncDual := tFl.truncGE 0 ⋙ tFl.truncLE 1
    let dEt := (Sheaf.moduleDirectImage vU).map dFl
    let conormal := DerivedCategory.Q.obj ((cochainDoubleFunctor EtU (-1)).obj (Arrow.mk dEt))
    let dualArrow := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ FlU)).map dFl.op)
    let dual := DerivedCategory.Q.obj ((cochainDoubleFunctor FlU 0).obj dualArrow)
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let RHom : (DerivedCategory.{w} FlU)ᵒᵖ ⥤ DerivedCategory.{w} FlU :=
      (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let Dslice : (DerivedCategory.{w} EtU)ᵒᵖ ⥤ DerivedCategory.{w} FlU :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vU).op ⋙ RHom
    ∀ θ : dual ⟶ Dslice.obj (op conormal), isSignedTwoTermDualMap U V R T vU dFl θ →
      IsIso ((homologyFunctor FlU 0).map θ) → IsIso ((homologyFunctor FlU 1).map θ) →
      ∃ (δ : dual ≅ truncDual.obj dual) (e : dual ≅ truncDual.obj (Dslice.obj (op conormal))),
        δ.hom ≫ (tFl.truncLEι 1).app ((tFl.truncGE 0).obj dual) = (tFl.truncGEπ 0).app dual ∧
        e.hom = δ.hom ≫ truncDual.map θ ∧ isSignedTwoTermDualComparison U V R T vU dFl e := by
  intro EtU FlU tFl truncDual dEt conormal dualArrow dual RHom Dslice θ h hzero hone
  have hi : IsIso (truncDual.map θ) := by
    apply (isIso_interval_map_iff θ 0 1).2
    intro i ha hb
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact hzero
    · exact hone
  obtain ⟨δ, hδ⟩ := double_interval_iso dualArrow
  refine ⟨δ, δ ≪≫ asIso (truncDual.map θ), hδ, rfl, ?_⟩
  delta isSignedTwoTermDualMap at h
  obtain ⟨dualIso, counitChain, evalToRHom, h₀, h₁, h₂, h₃, h₄, h₆⟩ := h
  delta isSignedTwoTermDualComparison
  refine ⟨dualIso, counitChain, evalToRHom, δ, h₀, h₁, h₂, h₃, h₄, hδ, ?_⟩
  exact congrArg (fun f => δ.hom ≫ truncDual.map f) h₆

section Roof

open HomologicalComplex

variable {E : Type*} [Category* E] [Abelian E]

set_option backward.isDefEq.respectTransparency false in
/-- A complex supported in degrees zero and one can be presented by a
single arrow compatibly with every map from it to another such double. -/
theorem double_presentation_with_maps (K : CochainComplex E ℤ)
    [K.IsStrictlyGE 0] [K.IsStrictlyLE 1] :
    let D := cochainDoubleFunctor E 0
    ∃ (W : Arrow E) (i : D.obj W ≅ K), ∀ (B : Arrow E) (g : K ⟶ D.obj B),
      ∃ u : W ⟶ B, D.map u = i.hom ≫ g := by
  intro D
  let W := Arrow.mk (K.d 0 1)
  let rel : (ComplexShape.up ℤ).Rel 0 1 := rfl
  let j := mkHomFromDouble (f := K.d 0 1) rel (by decide) (K := K)
    (𝟙 _) (𝟙 _) (by simp) (by
      intro k hk
      change (1 : ℤ) + 1 = k at hk
      exact (K.isZero_of_isStrictlyLE 1 k (by omega)).eq_of_tgt _ _)
  have hj : ∀ n, IsIso (j.f n) := by
    intro n
    by_cases h₀ : n = 0
    · subst n
      dsimp only [j]
      rw [mkHomFromDouble_f₀]
      infer_instance
    by_cases h₁ : n = 1
    · subst n
      dsimp only [j]
      rw [mkHomFromDouble_f₁]
      infer_instance
    apply (isZero_double_X (K.d 0 1) rel n h₀ h₁).isIso
    rcases lt_or_ge n 0 with h | h
    · exact K.isZero_of_isStrictlyGE 0 n h
    · exact K.isZero_of_isStrictlyLE 1 n (by omega)
  have := HomologicalComplex.Hom.isIso_of_components j
  let e := asIso j
  refine ⟨W, e, ?_⟩
  intro B g
  change K ⟶ double B.hom rel at g
  let i₀ := doubleXIso₀ B.hom rel
  let i₁ := doubleXIso₁ B.hom rel (by decide)
  have hcomm : (g.f 0 ≫ i₀.hom) ≫ B.hom = K.d 0 1 ≫ g.f 1 ≫ i₁.hom := by
    have hc := g.comm 0 1
    change g.f 0 ≫ (double B.hom rel).d 0 1 = K.d 0 1 ≫ g.f 1 at hc
    rw [double_d _ _ (by decide)] at hc
    simpa only [i₀, i₁, Category.assoc, Iso.inv_hom_id, Category.comp_id] using
      congrArg (fun z => z ≫ i₁.hom) hc
  let u : W ⟶ B := Arrow.homMk (g.f 0 ≫ i₀.hom) (g.f 1 ≫ i₁.hom) hcomm
  refine ⟨u, ?_⟩
  change (cochainDoubleFunctor E 0).map u = j ≫ g
  apply from_double_hom_ext (hi₀₁ := rel)
  · rw [cochainDoubleFunctor_map_f0, comp_f]
    dsimp only [j]
    rw [mkHomFromDouble_f₀]
    have hu : u.left = g.f 0 ≫ i₀.hom := rfl
    rw [hu]
    simp only [i₀, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl

  · rw [cochainDoubleFunctor_map_f1_zero, comp_f]
    dsimp only [j]
    rw [mkHomFromDouble_f₁]
    have hu : u.right = g.f 1 ≫ i₁.hom := rfl
    rw [hu]
    simp only [i₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl


/-- Any derived isomorphism of two doubles in degrees zero and one is
represented by a roof of arrows whose legs both become isomorphisms. -/
theorem exists_double_roof [HasDerivedCategory.{w} E] (A B : Arrow E) :
    let D := cochainDoubleFunctor E 0
    let F := D ⋙ DerivedCategory.Q
    ∀ (f : F.obj A ⟶ F.obj B), IsIso f →
      ∃ (W : Arrow E) (l : W ⟶ A) (r : W ⟶ B),
        IsIso (F.map l) ∧ IsIso (F.map r) ∧ F.map l ≫ f = F.map r := by
  intro D F f hf
  have ge (d : Arrow E) : (D.obj d).IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi =>
      isZero_double_X d.hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl) i (by omega) (by omega)
  have le : (D.obj A).IsStrictlyLE 1 :=
    (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi =>
      isZero_double_X A.hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl) i (by omega) (by omega)
  obtain ⟨K, h₀, h₁, s, hs, g, h⟩ :=
    DerivedCategory.right_fac_of_isStrictlyLE_of_isStrictlyGE
      (X := D.obj A) (Y := D.obj B) 0 1 f
  obtain ⟨W, e, lift⟩ := double_presentation_with_maps K
  obtain ⟨l, hl⟩ := lift A s
  obtain ⟨r, hr⟩ := lift B g
  have il : IsIso (F.map l) := by
    change IsIso (DerivedCategory.Q.map (D.map l))
    rw [hl, Functor.map_comp]
    infer_instance
  have fac : F.map l ≫ f = F.map r := by
    change DerivedCategory.Q.map (D.map l) ≫ f = DerivedCategory.Q.map (D.map r)
    rw [hl, hr, Functor.map_comp, Functor.map_comp, h, Category.assoc, IsIso.hom_inv_id_assoc]
  exact ⟨W, l, r, il, by rw [← fac]; infer_instance, fac⟩

/-- Realize a given isomorphism to a truncated derived object by a
roof with the prescribed good truncation on its right. -/
theorem exists_good_truncation_roof [HasDerivedCategory.{w} E]
    (K : CochainComplex E ℤ) (X : DerivedCategory.{w} E) (rep : DerivedCategory.Q.obj K ≅ X)
    (A B : Arrow E) (e : B ≅ (goodTruncationArrow E).obj K) :
    let F := cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q
    let t := DerivedCategory.TStructure.t (C := E)
    let Y := (t.truncGE 0 ⋙ t.truncLE 1).obj X
    ∀ (f : F.obj A ⟶ Y), IsIso f →
      ∃ (truncation : F.obj B ≅ Y) (W : Arrow E) (l : W ⟶ A) (r : W ⟶ B),
        isGoodTruncationComparison K X rep B e truncation ∧
        IsIso (F.map l) ∧ IsIso (F.map r) ∧ F.map l ≫ f = F.map r ≫ truncation.hom := by
  intro F t Y f hf
  obtain ⟨i, hi⟩ := exists_isGoodTruncationComparison K X rep B e
  obtain ⟨W, l, r, hl, hr, fac⟩ := exists_double_roof A B (f ≫ i.inv) (by infer_instance)
  refine ⟨i, W, l, r, hi, hl, hr, ?_⟩
  rw [← fac, Category.assoc, Category.assoc, i.inv_hom_id, Category.comp_id]

end Roof

set_option backward.isDefEq.respectTransparency false in
/-- The signed dual and conormal maps determine the arrow roof for the
chart once they induce isomorphisms on the two relevant cohomology groups.
The right arrow is any specified model of the restricted good truncation. -/
theorem exists_signed_dual_roof
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (vU : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
    {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (dFl : M ⟶ G) :
    let EtU := SheafOfModules.{w} (ringCatSheaf (R.over U))
    let FlU := SheafOfModules.{w} (ringCatSheaf (T.over V))
    let tFl := DerivedCategory.TStructure.t (C := FlU)
    let truncDual := tFl.truncGE 0 ⋙ tFl.truncLE 1
    let dEt := (Sheaf.moduleDirectImage vU).map dFl
    let conormal := DerivedCategory.Q.obj ((cochainDoubleFunctor EtU (-1)).obj (Arrow.mk dEt))
    let dualArrow := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ FlU)).map dFl.op)
    let dual := DerivedCategory.Q.obj ((cochainDoubleFunctor FlU 0).obj dualArrow)
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let RHom : (DerivedCategory.{w} FlU)ᵒᵖ ⥤ DerivedCategory.{w} FlU :=
      (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let Dslice : (DerivedCategory.{w} EtU)ᵒᵖ ⥤ DerivedCategory.{w} FlU :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vU).op ⋙ RHom
    let F := cochainDoubleFunctor FlU 0 ⋙ DerivedCategory.Q
    ∀ (LU : DerivedCategory.{w} EtU) (μ : LU ⟶ conormal)
      (KU : DerivedCategory.{w} FlU) (restriction : Dslice.obj (op LU) ≅ KU)
      (Krep : CochainComplex FlU ℤ) (rep : DerivedCategory.Q.obj Krep ≅ KU)
      (B : Arrow FlU) (e : B ≅ (goodTruncationArrow FlU).obj Krep),
      (∀ θ : dual ⟶ Dslice.obj (op conormal), isSignedTwoTermDualMap U V R T vU dFl θ →
        IsIso ((homologyFunctor FlU 0).map θ) ∧ IsIso ((homologyFunctor FlU 1).map θ)) →
      (∀ i : ℤ, 0 ≤ i → i ≤ 1 → IsIso ((homologyFunctor FlU i).map (Dslice.map μ.op))) →
      ∃ signedDual : dual ≅ truncDual.obj (Dslice.obj (op conormal)),
        isSignedTwoTermDualComparison U V R T vU dFl signedDual ∧
        let induced := signedDual.hom ≫ truncDual.map (Dslice.map μ.op) ≫
          (truncDual.mapIso restriction).hom
        IsIso induced ∧
        ∃ (truncation : F.obj B ≅ truncDual.obj KU)
          (W : Arrow FlU) (l : W ⟶ dualArrow) (r : W ⟶ B),
          isGoodTruncationComparison Krep KU rep B e truncation ∧
          IsIso (F.map l) ∧ IsIso (F.map r) ∧ F.map l ≫ induced = F.map r ≫ truncation.hom := by
  intro EtU FlU tFl truncDual dEt conormal dualArrow dual RHom Dslice F
    LU μ KU restriction Krep rep B e hdual hμ
  obtain ⟨θ, hθ⟩ := exists_signed_dual_map U V R T vU dFl
  obtain ⟨hz, ho⟩ := hdual θ hθ
  obtain ⟨_, signedDual, -, -, hs⟩ :=
    isSignedTwoTermDualMap.exists_comparison U V R T vU dFl θ hθ hz ho
  have hi : IsIso (truncDual.map (Dslice.map μ.op)) :=
    (isIso_interval_map_iff _ 0 1).2 hμ
  let induced := signedDual.hom ≫ truncDual.map (Dslice.map μ.op) ≫
    (truncDual.mapIso restriction).hom
  have hu : IsIso induced := by unfold induced; infer_instance
  exact ⟨signedDual, hs, hu, exists_good_truncation_roof Krep KU rep dualArrow B e induced hu⟩

end HodgeAtoms.Stack
