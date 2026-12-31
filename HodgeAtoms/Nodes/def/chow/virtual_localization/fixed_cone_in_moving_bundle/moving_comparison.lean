module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.ShortComplex.Exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.cycle_value
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.SplitTorusWeightProjectorSplitting
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.dmSmallHasCoproducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api

public section

section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HodgeAtoms

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- Read a derived map on the last term of a complex, retaining the actual
presentation of its degree-zero cohomology. -/
theorem exists_topCokernel_of_derivedMap (K : CochainComplex A ℤ)
    (hd : K.d 0 1 = 0) {M N : A}
    (ψ : DerivedCategory.Q.obj K ⟶ (DerivedCategory.singleFunctor A 0).obj N)
    (e : (DerivedCategory.homologyFunctor A 0).obj (DerivedCategory.Q.obj K) ≅ M)
    (i : M ⟶ N)
    (he : (DerivedCategory.homologyFunctor A 0).map ψ ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso A 0).hom.app N = e.hom ≫ i) :
    ∃ (j : (CochainComplex.singleFunctor A 0).obj (K.X 0) ⟶ K)
      (q : K.X 0 ⟶ M) (h : K.d (-1) 0 ≫ q = 0),
      j.f 0 = (singleObjXSelf (ComplexShape.up ℤ) 0 (K.X 0)).hom ∧
      DerivedCategory.Q.map j ≫ ψ = (DerivedCategory.singleFunctor A 0).map (q ≫ i) ∧
      q = (DerivedCategory.singleFunctorCompHomologyFunctorIso A 0).inv.app (K.X 0) ≫
        (DerivedCategory.homologyFunctor A 0).map (DerivedCategory.Q.map j) ≫ e.hom ∧
      IsIso (cokernel.desc (K.d (-1) 0) q h) ∧ Epi q ∧
      (ShortComplex.mk (K.d (-1) 0) q h).Exact := by
  have hz : ∀ n, (ComplexShape.up ℤ).Rel 0 n → 𝟙 (K.X 0) ≫ K.d 0 n = 0 := by
    intro n hn
    have : n = 1 := by simpa using hn.symm
    rw [this, hd, comp_zero]
  let j : (CochainComplex.singleFunctor A 0).obj (K.X 0) ⟶ K :=
    mkHomFromSingle (𝟙 _) hz
  let H := DerivedCategory.homologyFunctor A 0
  let s := DerivedCategory.singleFunctorCompHomologyFunctorIso A 0
  let p := s.inv.app (K.X 0) ≫ H.map (DerivedCategory.Q.map j)
  let b := (DerivedCategory.homologyFunctorFactors A 0).app K ≪≫
    K.isoHomologyι 0 1 (by simp) hd
  have hp : p ≫ b.hom = K.pOpcycles 0 := by
    have hc : p ≫ (DerivedCategory.homologyFunctorFactors A 0).hom.app K =
        K.liftCycles (𝟙 (K.X 0)) (0 + 1) (by simp) (hz _ (by simp)) ≫ K.homologyπ 0 := by
      unfold p
      rw [Category.assoc]
      exact singleHomology_map_mkHomFromSingle 0 (𝟙 (K.X 0)) hz
    change p ≫ (DerivedCategory.homologyFunctorFactors A 0).hom.app K ≫ K.homologyι 0 = _
    rw [← Category.assoc, hc, Category.assoc, homology_π_ι, ← Category.assoc,
      liftCycles_i]
    exact Category.id_comp (K.pOpcycles 0)
  let d := K.d (-1) 0
  let hc := K.opcyclesIsCokernel (-1) 0 (by simp)
  let a : cokernel d ≅ K.opcycles 0 := (cokernelIsCokernel d).coconePointUniqueUpToIso hc
  have ha : cokernel.π d ≫ a.hom = K.pOpcycles 0 :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel d) hc
      WalkingParallelPair.one
  let u := a ≪≫ b.symm ≪≫ e
  let q := cokernel.π d ≫ u.hom
  have hq : q = p ≫ e.hom := by
    change cokernel.π d ≫ a.hom ≫ b.inv ≫ e.hom = _
    rw [← Category.assoc, ha, ← hp, Category.assoc, Iso.hom_inv_id_assoc]
  have h : d ≫ q = 0 := by unfold q; rw [← Category.assoc, cokernel.condition, zero_comp]
  refine ⟨j, q, h, ?_, ?_, hq.trans (Category.assoc _ _ _), ?_, ?_, ?_⟩
  · exact (mkHomFromSingle_f (𝟙 _) hz).trans (Category.comp_id _)
  · obtain ⟨f, hf⟩ := (DerivedCategory.singleFunctor A 0).map_surjective
      (show (DerivedCategory.singleFunctor A 0).obj (K.X 0) ⟶ _ from
        DerivedCategory.Q.map j ≫ ψ)
    change (DerivedCategory.singleFunctor A 0).map f = DerivedCategory.Q.map j ≫ ψ at hf
    suffices f = q ≫ i by exact hf.symm.trans (congrArg (DerivedCategory.singleFunctor A 0).map this)
    have hn : s.inv.app (K.X 0) ≫ H.map ((DerivedCategory.singleFunctor A 0).map f) ≫
        s.hom.app N = f := NatIso.naturality_1 s f
    rw [← hn, hf, Functor.map_comp, Category.assoc, he, hq]
    simp only [p, Category.assoc]
  · have hu : cokernel.desc d q h = u.hom := by
      rw [← cancel_epi (cokernel.π d), cokernel.π_desc]
    change IsIso (cokernel.desc d q h)
    rw [hu]
    infer_instance
  · exact epi_comp _ _
  · exact ShortComplex.exact_of_g_is_cokernel _ (cokernel.cokernelIso d q u rfl)

end HodgeAtoms

end

section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- An additive functor takes a splitting of a complementary projector to
the image of the corresponding complementary projector under an isomorphism. -/
theorem exists_movingImageIso {C A : Type*} [Category* C] [Preadditive C]
    [Category* A] [Abelian A] (H : C ⥤ A) [H.Additive]
    {K L : C} (i : L ⟶ K) (t : K ⟶ L) (p : K ⟶ K)
    (hi : i ≫ t = 𝟙 L) (ht : t ≫ i = 𝟙 K - p)
    {N M : A} (e : H.obj K ≅ N) (a : N ⟶ N)
    (ha : H.map p ≫ e.hom = e.hom ≫ a)
    (u : M ≅ image (𝟙 N - a)) (d : M ⟶ N)
    (hu : u.hom ≫ image.ι (𝟙 N - a) = d) :
    ∃ v : H.obj L ≅ M, v.hom ≫ d = H.map i ≫ e.hom := by
  let m := H.map i ≫ e.hom
  let r := e.inv ≫ H.map t
  have hmr : m ≫ r = 𝟙 _ := by
    unfold m r
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, hi, CategoryTheory.Functor.map_id]
  have hrm : r ≫ m = 𝟙 N - a := by
    unfold m r
    rw [Category.assoc, ← Category.assoc (H.map t), ← Functor.map_comp, ht,
      Functor.map_sub, CategoryTheory.Functor.map_id, Preadditive.sub_comp, Category.id_comp,
      ha, Preadditive.comp_sub, Iso.inv_hom_id, Iso.inv_hom_id_assoc]
  have : Mono m := mono_of_mono_fac hmr
  have : Epi r := epi_of_epi_fac hmr
  have : StrongEpi r := strongEpi_of_epi r
  refine ⟨image.isoStrongEpiMono r m hrm ≪≫ u.symm, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, ← hu, Category.assoc, Iso.inv_hom_id_assoc,
    image.isoStrongEpiMono_hom_comp_ι]

end HodgeAtoms

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- Projection away from the trivial character splits the moving inclusion. -/
theorem SplitTorusWeightProjectorSplitting.exists_movingRetr
    {X : StackInGroupoids.{u}} {r : ℕ} {hY : IsDeligneMumford X}
    {K : DerivedCategory.{u + 1} (DifferentialStackModules X)}
    {p : TauCeti.SplitTorus.characterGroup (Fin r) → (K ⟶ K)}
    (W : SplitTorusWeightProjectorSplitting r hY K p) :
    ∃ t : K ⟶ W.movingCoproduct.cocone.pt,
      W.movingIncl ≫ t = 𝟙 _ ∧ t ≫ W.movingIncl = 𝟙 K - p 1 := by
  classical
  let _ := dmSmallHasCoproducts X
  let β := ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r))
  let F : β → DerivedCategory.{u + 1} (DifferentialStackModules X) :=
    fun χ => W.summand χ.down
  let a : ∐ F ⟶ K := Sigma.desc (f := F) (fun χ => (W.split χ.down).i)
  have : IsIso a := W.directSum_isIso
  let b : ∐ F ⟶ W.movingCoproduct.cocone.pt :=
    Sigma.desc (f := F) (fun χ =>
      if h : χ.down = 1 then 0 else W.movingCoproduct.cocone.ι.app ⟨⟨⟨χ.down, h⟩⟩⟩)
  have ha (χ : β) : Sigma.ι F χ ≫ a = (W.split χ.down).i :=
    by unfold a; rw [Sigma.ι_comp_desc]
  have hb (χ : β) : (W.split χ.down).i ≫ inv a ≫ b =
      if h : χ.down = 1 then 0 else W.movingCoproduct.cocone.ι.app ⟨⟨⟨χ.down, h⟩⟩⟩ := by
    rw [← ha χ, Category.assoc, IsIso.hom_inv_id_assoc]
    unfold b
    rw [Sigma.ι_comp_desc]
  refine ⟨inv a ≫ b, ?_, ?_⟩
  · apply W.movingCoproduct.isColimit.hom_ext
    rintro ⟨⟨⟨χ, hχ⟩⟩⟩
    rw [Category.comp_id, ← Category.assoc, W.movingι_incl]
    exact (hb ⟨χ⟩).trans (dite_eq_right hχ)
  · rw [← cancel_epi a]
    apply Sigma.hom_ext
    intro χ
    rw [← Category.assoc (Sigma.ι F χ) a, ha χ, ← Category.assoc (Sigma.ι F χ) a, ha χ,
      ← Category.assoc, hb χ,
      Preadditive.comp_sub, Category.comp_id]
    rcases χ with ⟨x⟩
    by_cases h : x = 1
    · subst x
      rw [dite_eq_left (show (ULift.up.{u + 1}
        (1 : TauCeti.SplitTorus.characterGroup (Fin r))).down = 1 from rfl),
        zero_comp, ← W.split_r_i 1, ← Category.assoc,
        (W.split 1).retract, Category.id_comp, sub_self]
    · have ho : p x ≫ p 1 = 0 :=
        congrArg (fun f : CategoryTheory.End K => f.asHom)
          (W.projectors_orthogonal.ortho (Ne.symm h))
      have hk : (W.split x).i ≫ p 1 = 0 := by
        rw [← W.split_r_i x] at ho
        have he := congrArg ((W.split x).i ≫ ·) ho
        rw [← Category.assoc, ← Category.assoc, (W.split x).retract,
          Category.id_comp, comp_zero] at he
        exact he
      rw [dite_eq_right h, W.movingι_incl, hk, sub_zero]

end HodgeAtoms

end

section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

seal DerivedCategory.Q HodgeAtoms.Stack.RelativeDmCotangentPresentation.cotangentObject in
/-- The degree-zero comparison obtained by augmenting a truncated obstruction
map remains an isomorphism on degree-zero cohomology after derived pullback. -/
theorem exists_pullbackAugmentation_isoH0 {S : Scheme.{u}} {X : StackOver S}
    {F : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X.X)
    (hX : IsDeligneMumford X.X) (hF : IsDeligneMumford F)
    (A : RelativeDmCotangentPresentation X.toBase)
    {E : DerivedCategory (DifferentialStackModules X.X)}
    (φ : E ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj
      (A.cotangentObject hX (schemeStack_isDeligneMumford S).isAlgebraicStack))
    (hE : PerfectAmplitudeComplex X.X hX E)
    (hφ : IsIso ((DerivedCategory.homologyFunctor _ 0).map φ)) :
    ∃ aug : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (A.cotangentObject hX (schemeStack_isDeligneMumford S).isAlgebraicStack) ⟶
          dmDegreeZero (dmBaseDifferentials hX X.toBase),
      (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ ≫ aug =
        dmCotangentToDifferentials (X := X) hX A ∧
      IsIso ((DerivedCategory.homologyFunctor _ 0).map
        ((dmStackDerivedPullback i hX hF).map (φ ≫ aug) ≫
          dmDegreeZeroPullback i hX hF (dmBaseDifferentials hX X.toBase))) := by
  obtain ⟨aug, haug⟩ := (existsUnique_dmTruncation_desc
    (dmCotangentToDifferentials (X := X) hX A)).exists
  refine ⟨aug, haug, ?_⟩
  let H := DerivedCategory.homologyFunctor (DifferentialStackModules X.X) 0
  let π := (DerivedCategory.TStructure.t.truncGEπ (-1)).app
    (A.cotangentObject hX (schemeStack_isDeligneMumford S).isAlgebraicStack)
  have : IsIso (H.map π) :=
    DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app _ (by decide : (-1 : ℤ) ≤ 0)
  have : IsIso (H.map π ≫ H.map aug) := by
    unfold π
    rw [← Functor.map_comp, haug]
    exact isIso_homologyFunctor_zero_dmCotangentToDifferentials (X := X) hX A
  have : IsIso (H.map aug) := IsIso.of_isIso_comp_left (H.map π) (H.map aug)
  have : IsIso (H.map φ) := hφ
  have hcomp : IsIso (H.map (φ ≫ aug)) := by
    rw [Functor.map_comp]
    infer_instance
  have hle : E.IsLE 0 := (DerivedCategory.isLE_iff E 0).2 fun n hn =>
    (perfectAmplitudeComplex_qc_bounded hX E hE).2 n (by omega) (by omega)
  have := isIso_homologyFunctor_zero_dmStackDerivedPullback_map i hX hF hle
    (M := dmDegreeZero (dmBaseDifferentials hX X.toBase)) (by infer_instance) (φ ≫ aug) hcomp
  have := isIso_homologyFunctor_zero_dmDegreeZeroPullback i hX hF (dmBaseDifferentials hX X.toBase)
  rw [Functor.map_comp]
  infer_instance

end HodgeAtoms

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- The chain-level presentation of the moving part of a degree-zero comparison.
The chosen projection is compatible both with the derived map and with its map
on degree-zero cohomology. -/
theorem SplitTorusWeightProjectorSplitting.exists_movingCokernel
    {X : StackInGroupoids.{u}} {r : ℕ} {hY : IsDeligneMumford X}
    {K : DerivedCategory.{u + 1} (DifferentialStackModules X)}
    {p : TauCeti.SplitTorus.characterGroup (Fin r) → (K ⟶ K)}
    (W : SplitTorusWeightProjectorSplitting r hY K p)
    (R : CochainComplex (DifferentialStackModules X) ℤ)
    (hR : R.d 0 1 = 0) (b : DerivedCategory.Q.obj R ≅ W.movingCoproduct.cocone.pt)
    {N M : DifferentialStackModules X}
    (φ : K ⟶ (DerivedCategory.singleFunctor _ 0).obj N)
    (hφ : IsIso ((DerivedCategory.homologyFunctor _ 0).map φ))
    (a : N ⟶ N) (d : M ⟶ N) (u : M ≅ image (𝟙 N - a))
    (hu : u.hom ≫ image.ι (𝟙 N - a) = d) :
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules X) 0
    let s := DerivedCategory.singleFunctorCompHomologyFunctorIso (DifferentialStackModules X) 0
    let e := asIso (H.map φ) ≪≫ s.app N
    H.map (p 1) ≫ e.hom = e.hom ≫ a →
    IsSplitMono d ∧
    ∃ (j : (CochainComplex.singleFunctor _ 0).obj (R.X 0) ⟶ R)
      (q : R.X 0 ⟶ M) (h : R.d (-1) 0 ≫ q = 0),
      j.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (R.X 0)).hom ∧
      DerivedCategory.Q.map j ≫ b.hom ≫ W.movingIncl ≫ φ =
        (DerivedCategory.singleFunctor _ 0).map (q ≫ d) ∧
      q ≫ d = s.inv.app (R.X 0) ≫ H.map (DerivedCategory.Q.map j) ≫
        H.map b.hom ≫ H.map W.movingIncl ≫ e.hom ∧
      IsIso (cokernel.desc (R.d (-1) 0) q h) ∧ Epi q ∧
      (ShortComplex.mk (R.d (-1) 0) q h).Exact := by
  intro H s e ha
  obtain ⟨t, hi, ht⟩ := W.exists_movingRetr
  obtain ⟨v, hv⟩ := exists_movingImageIso H W.movingIncl t (p 1) hi ht e a ha u d hu
  constructor
  · refine IsSplitMono.mk' ⟨e.inv ≫ H.map t ≫ v.hom, ?_⟩
    rw [← cancel_epi v.hom, Category.comp_id, ← Category.assoc, hv, Category.assoc,
      Iso.hom_inv_id_assoc, ← Category.assoc, ← Functor.map_comp, hi, CategoryTheory.Functor.map_id,
      Category.id_comp]
  · let w := H.mapIso b ≪≫ v
    have hw : H.map (b.hom ≫ W.movingIncl ≫ φ) ≫ s.hom.app N = w.hom ≫ d := by
      change _ = (H.map b.hom ≫ v.hom) ≫ d
      rw [Category.assoc, hv, Functor.map_comp, Functor.map_comp, Category.assoc,
        Category.assoc]
      rfl
    obtain ⟨j, q, h, hj, hc, hq, hrest⟩ :=
      exists_topCokernel_of_derivedMap R hR (b.hom ≫ W.movingIncl ≫ φ) w d hw
    refine ⟨j, q, h, hj, hc, ?_, hrest⟩
    rw [hq, Category.assoc, Category.assoc]
    change _ ≫ _ ≫ (H.map b.hom ≫ v.hom) ≫ d = _
    rw [Category.assoc (H.map b.hom), hv]

end HodgeAtoms

end

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- Cancel a commuting square on the right when its bottom edge is monic. -/
theorem map_comp_square_iff_of_mono {C D : Type*} [Category* C] [Category* D]
    (P A : C ⥤ D) {L M N : C} (q : L ⟶ M) (d : M ⟶ N) [Mono (A.map d)]
    (l : P.obj L ⟶ A.obj L) (m : P.obj M ⟶ A.obj M) (n : P.obj N ⟶ A.obj N)
    (hd : P.map d ≫ n = m ≫ A.map d) :
    P.map (q ≫ d) ≫ n = l ≫ A.map (q ≫ d) ↔ P.map q ≫ m = l ≫ A.map q := by
  rw [P.map_comp, A.map_comp, Category.assoc, hd, ← Category.assoc, ← Category.assoc l]
  exact cancel_mono (A.map d)

/-- To test equivariance of the conormal quotient one may compose with
the split inclusion of the moving differentials. -/
theorem isEquivariantModuleHom_comp_splitMono_iff {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let Z := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let hP := groupSchemeActionProduct_isDeligneMumford T Z hY
    let hQ := groupSchemeActionTriple_isDeligneMumford T Z hY
    let act := trivialDmStackGroupAction T Y
    ∀ {L M N : DifferentialStackModules Z.X}
      (l : DmStackModuleLinearization S T.X hY act hP hQ L)
      (m : DmStackModuleLinearization S T.X hY act hP hQ M)
      (n : DmStackModuleLinearization S T.X hY act hP hQ N)
      (q : L ⟶ M) (d : M ⟶ N), IsSplitMono d →
      IsEquivariantModuleHom r Y hY m n d →
      (IsEquivariantModuleHom r Y hY l n (q ≫ d) ↔ IsEquivariantModuleHom r Y hY l m q) := by
  intro T Z hP hQ act L M N l m n q d hd he
  let P := dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X Z) hY hP
  let A := dmModulePullback act.smul hY hP
  exact (isEquivariantModuleHom_iff r Y hY l n (q ≫ d)).trans
    ((map_comp_square_iff_of_mono P A q d l.lin.hom m.lin.hom n.lin.hom
      ((isEquivariantModuleHom_iff r Y hY m n d).mp he)).trans
        (isEquivariantModuleHom_iff r Y hY l m q).symm)

end HodgeAtoms
