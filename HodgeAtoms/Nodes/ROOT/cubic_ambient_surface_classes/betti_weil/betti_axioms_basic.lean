module

public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_first_chern_data
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.GlobalSectionsAxiom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_pullback_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.complex_point_disjoint_open_cover_homeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class.complex_points_connected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additive.child2
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import TauCeti.AlgebraicTopology.Cohomology.Additivity.Basic
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import StacksFrontier.AlgebraicGeometry.ProperGeomConnected.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.ConnectedIrreducible
import StacksFrontier.AlgebraicGeometry.WeilDeRham.TraceAxiomAlgClosed

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DirectSum Opposite
open scoped MonoidalCategory
open Stacks.WeilCohomology Stacks.WeilCohomology.SmoothProjectiveScheme

namespace HodgeAtoms.BettiWeil

/-- The coprojections of a binary coproduct of schemes are open immersions whose ranges are
complementary clopen opens. -/
private theorem binaryCofan_open_compl {A B C : Scheme.{0}} {f : A ⟶ C} {g : B ⟶ C}
    (hc : IsColimit (BinaryCofan.mk f g)) :
    IsOpenImmersion f ∧ IsOpenImmersion g ∧
      Disjoint (Set.range f.base) (Set.range g.base) ∧
      Set.range f.base ∪ Set.range g.base = Set.univ := by
  let e := hc.coconePointUniqueUpToIso (coprodIsCoprod A B)
  have hf : coprod.inl ≫ e.inv = f :=
    hc.comp_coconePointUniqueUpToIso_inv (coprodIsCoprod _ _) ⟨WalkingPair.left⟩
  have hg : coprod.inr ≫ e.inv = g :=
    hc.comp_coconePointUniqueUpToIso_inv (coprodIsCoprod _ _) ⟨WalkingPair.right⟩
  have hof : IsOpenImmersion f := by
    rw [← hf]
    exact @IsOpenImmersion.comp _ _ _ _ e.inv inferInstance inferInstance
  have hog : IsOpenImmersion g := by
    rw [← hg]
    exact @IsOpenImmersion.comp _ _ _ _ e.inv inferInstance inferInstance
  have htop := (TopCat.binaryCofan_isColimit_iff _).mp
    ⟨mapIsColimitOfPreservesOfIsColimit Scheme.forgetToTop.{0} _ _ hc⟩
  exact ⟨hof, hog, htop.2.2.disjoint, Set.eq_univ_iff_forall.2 fun x =>
    htop.2.2.codisjoint.eq_top ▸ Set.mem_univ x⟩

/-- Bijectivity of restriction on degree-`n` rational singular cohomology along a finite
disjoint open cover of a complex scheme. -/
theorem bettiNatPiece_disjointOpenCover_bijective
    (Z : (SmoothProjectiveScheme ℂ).FullSubcategory) {I : Type 0} [Fintype I]
    (U : I → Z.obj.left.Opens)
    (hpair : Pairwise fun i j => Disjoint (U i).carrier (U j).carrier)
    (hcover : (⋃ i, (U i).carrier) = Set.univ) (n : ℕ) :
    Function.Bijective
      (fun c : bettiNatPiece Z n =>
        fun i : I =>
          (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℚ)) (k := ℚ)
            (M := 𝟙_ (ModuleCat.{0} ℚ))
            (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Z.obj (U i)))) n).hom c) := by
  let S : I → TopCat.{0} := fun i =>
    TopCat.of (ComplexPoint (ComplexPoint.openScheme Z.obj (U i)))
  let inc : ∀ i : I, S i ⟶ bettiSpace Z := fun i =>
    TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Z.obj (U i)))
  obtain ⟨eHomeo, hInclusion⟩ := complexPoint_disjointOpenCover_homeomorph Z.obj U hpair hcover
  let eTop : TopCat.of (Σ i : I, S i) ≅ bettiSpace Z := TopCat.isoOfHomeo eHomeo
  have heComp : ∀ i : I, TopCat.sigmaι S i ≫ eTop.hom = inc i := by
    intro i
    ext x : 1
    exact hInclusion i x
  let isLimSigma := TauCeti.isLimitFanSingularCohomology S (ModuleCat.{0} ℚ)
    (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) n
  let eCoh : (bettiSpace Z).singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) n ≅
      (TopCat.of (Σ i : I, S i)).singularCohomology
        (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) n :=
    (TauCeti.singularCohomologyFunctor (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) n).mapIso
      eTop.op
  have hbijSigma : Function.Bijective
      (fun c : (TopCat.of (Σ i : I, S i)).singularCohomology
          (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) n =>
        fun i : I =>
          (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℚ)) (k := ℚ)
            (M := 𝟙_ (ModuleCat.{0} ℚ)) (TopCat.sigmaι S i) n).hom c) := by
    refine ⟨fun x y hxy => ?_, fun v => ?_⟩
    · let fx : ModuleCat.of ℚ ℚ ⟶
          (TopCat.of (Σ i : I, S i)).singularCohomology
            (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) n :=
        ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ x)
      let fy : ModuleCat.of ℚ ℚ ⟶
          (TopCat.of (Σ i : I, S i)).singularCohomology
            (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) n :=
        ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ y)
      have hfg : fx = fy := isLimSigma.hom_ext fun j => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        have hj := congrFun hxy j.as
        change (TopCat.singularCohomologyMap (TopCat.sigmaι S j.as) n).hom ((1 : ℚ) • x) =
          (TopCat.singularCohomologyMap (TopCat.sigmaι S j.as) n).hom ((1 : ℚ) • y)
        rw [one_smul, one_smul]
        exact hj
      have h1 := congrArg (fun f : ModuleCat.of ℚ ℚ ⟶ _ => f.hom (1 : ℚ)) hfg
      change (1 : ℚ) • x = (1 : ℚ) • y at h1
      simpa only [one_smul] using h1
    · let cFan : Fan (fun i : I => (S i).singularCohomology
          (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) n) :=
        Fan.mk (ModuleCat.of ℚ ℚ) (fun i => ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ (v i)))
      let l := isLimSigma.lift cFan
      refine ⟨l.hom (1 : ℚ), funext fun i => ?_⟩
      have hfac := congrArg (fun f : ModuleCat.of ℚ ℚ ⟶ _ => f.hom (1 : ℚ))
        (isLimSigma.fac cFan ⟨i⟩)
      change (TopCat.singularCohomologyMap (TopCat.sigmaι S i) n).hom (l.hom (1 : ℚ)) =
        (1 : ℚ) • v i at hfac
      simpa only [one_smul] using hfac
  have hcomp : (fun c : bettiNatPiece Z n => fun i : I =>
        (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℚ)) (k := ℚ)
          (M := 𝟙_ (ModuleCat.{0} ℚ)) (inc i) n).hom c) =
      (fun c => fun i : I =>
        (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} ℚ)) (k := ℚ)
          (M := 𝟙_ (ModuleCat.{0} ℚ)) (TopCat.sigmaι S i) n).hom c) ∘ eCoh.hom.hom := by
    funext c i
    have hmor : (TauCeti.singularCohomologyFunctor (𝟙_ (ModuleCat.{0} ℚ)) ℚ
        (𝟙_ (ModuleCat.{0} ℚ)) n).map (inc i).op =
      (TauCeti.singularCohomologyFunctor (𝟙_ (ModuleCat.{0} ℚ)) ℚ
        (𝟙_ (ModuleCat.{0} ℚ)) n).map eTop.hom.op ≫
        (TauCeti.singularCohomologyFunctor (𝟙_ (ModuleCat.{0} ℚ)) ℚ
          (𝟙_ (ModuleCat.{0} ℚ)) n).map (TopCat.sigmaι S i).op := by
      rw [← Functor.map_comp, ← op_comp, heComp i]
    exact ConcreteCategory.congr_hom hmor c
  rw [hcomp]
  exact hbijSigma.comp (ConcreteCategory.bijective_of_isIso eCoh.hom)

/-- **Axiom (A1)**: rational Betti cohomology is compatible with finite coproducts. -/
theorem betti_coproductAxiom : bettiFirstChernClassData.CoproductAxiom := by
  classical
  refine ⟨?_, ?_⟩
  · intro X hEmpty
    have hEmptyPt : IsEmpty (ComplexPoint X.obj) :=
      ⟨fun x => hEmpty.false (x.left.base (IsLocalRing.closedPoint ℂ))⟩
    have hsub : ∀ n : ℕ, Subsingleton (bettiNatPiece X n) := fun n =>
      ModuleCat.subsingleton_of_isZero
        (TauCeti.isZero_singularCohomology_of_isEmpty (C := ModuleCat.{0} ℚ)
          (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) (bettiSpace X) n)
    refine ⟨fun a b => DFinsupp.ext (fun n => Subsingleton.elim (a n) (b n))⟩
  · intro X Y Z i j ⟨hc⟩
    obtain ⟨hoi, hoj, hdisj, hunion⟩ := binaryCofan_open_compl hc
    have : IsOpenImmersion i.hom.left := hoi
    have : IsOpenImmersion j.hom.left := hoj
    let U : Fin 2 → Z.obj.left.Opens := Fin.cases i.hom.left.opensRange
      (fun _ => j.hom.left.opensRange)
    have hpair : Pairwise fun a b : Fin 2 => Disjoint (U a).carrier (U b).carrier := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · exact hdisj
      · exact hdisj.symm
      · exact (hab rfl).elim
    have hcover : (⋃ a : Fin 2, (U a).carrier) = Set.univ := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hz : z ∈ Set.range i.hom.left.base ∪ Set.range j.hom.left.base :=
        hunion.symm ▸ Set.mem_univ z
      rcases hz with hi | hj
      · exact ⟨0, hi⟩
      · exact ⟨1, hj⟩
    -- Identify `X` with `U 0` and `Y` with `U 1` over `Spec ℂ`
    let ei : X.obj ≅ ComplexPoint.openScheme Z.obj (U 0) :=
      Over.isoMk i.hom.left.isoOpensRange (by
        change i.hom.left.isoOpensRange.hom ≫ i.hom.left.opensRange.ι ≫ Z.obj.hom = X.obj.hom
        rw [Scheme.Hom.isoOpensRange_hom_ι_assoc]
        exact Over.w i.hom)
    let ej : Y.obj ≅ ComplexPoint.openScheme Z.obj (U 1) :=
      Over.isoMk j.hom.left.isoOpensRange (by
        change j.hom.left.isoOpensRange.hom ≫ j.hom.left.opensRange.ι ≫ Z.obj.hom = Y.obj.hom
        rw [Scheme.Hom.isoOpensRange_hom_ι_assoc]
        exact Over.w j.hom)
    have hi_fac : ei.hom ≫ ComplexPoint.openInclusion Z.obj (U 0) = i.hom :=
      Over.OverMorphism.ext (Scheme.Hom.isoOpensRange_hom_ι i.hom.left)
    have hj_fac : ej.hom ≫ ComplexPoint.openInclusion Z.obj (U 1) = j.hom :=
      Over.OverMorphism.ext (Scheme.Hom.isoOpensRange_hom_ι j.hom.left)
    have hdeg : ∀ n : ℕ, Function.Bijective (fun c : bettiNatPiece Z n =>
        ((TopCat.singularCohomologyMap (bettiMap i) n).hom c,
          (TopCat.singularCohomologyMap (bettiMap j) n).hom c)) := by
      intro n
      have hbij := bettiNatPiece_disjointOpenCover_bijective Z U hpair hcover n
      let e0 : TopCat.of (ComplexPoint (ComplexPoint.openScheme Z.obj (U 0))) ≅ bettiSpace X :=
        { hom := TopCat.ofHom (Point.continuousMap ei.inv)
          inv := TopCat.ofHom (Point.continuousMap ei.hom)
          hom_inv_id := by
            ext x
            change (x.left ≫ ei.inv.left) ≫ ei.hom.left = x.left
            rw [Category.assoc,
              show ei.inv.left ≫ ei.hom.left = 𝟙 _ from congrArg Over.Hom.left ei.inv_hom_id,
              Category.comp_id]
          inv_hom_id := by
            ext x
            change (x.left ≫ ei.hom.left) ≫ ei.inv.left = x.left
            rw [Category.assoc,
              show ei.hom.left ≫ ei.inv.left = 𝟙 _ from congrArg Over.Hom.left ei.hom_inv_id,
              Category.comp_id] }
      let e1 : TopCat.of (ComplexPoint (ComplexPoint.openScheme Z.obj (U 1))) ≅ bettiSpace Y :=
        { hom := TopCat.ofHom (Point.continuousMap ej.inv)
          inv := TopCat.ofHom (Point.continuousMap ej.hom)
          hom_inv_id := by
            ext x
            change (x.left ≫ ej.inv.left) ≫ ej.hom.left = x.left
            rw [Category.assoc,
              show ej.inv.left ≫ ej.hom.left = 𝟙 _ from congrArg Over.Hom.left ej.inv_hom_id,
              Category.comp_id]
          inv_hom_id := by
            ext x
            change (x.left ≫ ej.hom.left) ≫ ej.inv.left = x.left
            rw [Category.assoc,
              show ej.hom.left ≫ ej.inv.left = 𝟙 _ from congrArg Over.Hom.left ej.hom_inv_id,
              Category.comp_id] }
      let eCoh0 := (TauCeti.singularCohomologyFunctor (𝟙_ (ModuleCat.{0} ℚ)) ℚ
        (𝟙_ (ModuleCat.{0} ℚ)) n).mapIso e0.op
      let eCoh1 := (TauCeti.singularCohomologyFunctor (𝟙_ (ModuleCat.{0} ℚ)) ℚ
        (𝟙_ (ModuleCat.{0} ℚ)) n).mapIso e1.op
      have hmap0 : ∀ c : bettiNatPiece Z n,
          (TopCat.singularCohomologyMap (bettiMap i) n).hom c =
            eCoh0.inv.hom ((TopCat.singularCohomologyMap
              (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Z.obj (U 0)))) n).hom c) := by
        intro c
        have hmor : (TauCeti.singularCohomologyFunctor (𝟙_ (ModuleCat.{0} ℚ)) ℚ
            (𝟙_ (ModuleCat.{0} ℚ)) n).map (bettiMap i).op =
          (TauCeti.singularCohomologyFunctor (𝟙_ (ModuleCat.{0} ℚ)) ℚ
            (𝟙_ (ModuleCat.{0} ℚ)) n).map
            (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Z.obj (U 0)))).op ≫
            (TauCeti.singularCohomologyFunctor (𝟙_ (ModuleCat.{0} ℚ)) ℚ
              (𝟙_ (ModuleCat.{0} ℚ)) n).map e0.inv.op := by
          rw [← Functor.map_comp, ← op_comp]
          congr 2
          ext x
          change x.left ≫ i.hom.left = (x.left ≫ ei.hom.left) ≫ (U 0).ι
          rw [Category.assoc]
          exact congrArg (x.left ≫ ·) (congrArg Over.Hom.left hi_fac).symm
        exact ConcreteCategory.congr_hom hmor c
      have hmap1 : ∀ c : bettiNatPiece Z n,
          (TopCat.singularCohomologyMap (bettiMap j) n).hom c =
            eCoh1.inv.hom ((TopCat.singularCohomologyMap
              (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Z.obj (U 1)))) n).hom c) := by
        intro c
        have hmor : (TauCeti.singularCohomologyFunctor (𝟙_ (ModuleCat.{0} ℚ)) ℚ
            (𝟙_ (ModuleCat.{0} ℚ)) n).map (bettiMap j).op =
          (TauCeti.singularCohomologyFunctor (𝟙_ (ModuleCat.{0} ℚ)) ℚ
            (𝟙_ (ModuleCat.{0} ℚ)) n).map
            (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Z.obj (U 1)))).op ≫
            (TauCeti.singularCohomologyFunctor (𝟙_ (ModuleCat.{0} ℚ)) ℚ
              (𝟙_ (ModuleCat.{0} ℚ)) n).map e1.inv.op := by
          rw [← Functor.map_comp, ← op_comp]
          congr 2
          ext x
          change x.left ≫ j.hom.left = (x.left ≫ ej.hom.left) ≫ (U 1).ι
          rw [Category.assoc]
          exact congrArg (x.left ≫ ·) (congrArg Over.Hom.left hj_fac).symm
        exact ConcreteCategory.congr_hom hmor c
      have heq : (fun c : bettiNatPiece Z n =>
          ((TopCat.singularCohomologyMap (bettiMap i) n).hom c,
            (TopCat.singularCohomologyMap (bettiMap j) n).hom c)) =
          (fun p : (a : Fin 2) → (TopCat.of (ComplexPoint (ComplexPoint.openScheme Z.obj (U a)))).singularCohomology
              (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) n =>
            (eCoh0.inv.hom (p 0), eCoh1.inv.hom (p 1))) ∘
            (fun c => fun a : Fin 2 =>
              (TopCat.singularCohomologyMap
                (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Z.obj (U a)))) n).hom c) := by
        funext c
        exact Prod.ext (hmap0 c) (hmap1 c)
      rw [heq]
      refine Function.Bijective.comp ?_ hbij
      have h0b := ConcreteCategory.bijective_of_isIso eCoh0.inv
      have h1b := ConcreteCategory.bijective_of_isIso eCoh1.inv
      refine ⟨fun p q hpq => ?_, fun ⟨u, v⟩ => ?_⟩
      · funext a
        fin_cases a
        · exact h0b.1 (congrArg Prod.fst hpq)
        · exact h1b.1 (congrArg Prod.snd hpq)
      · obtain ⟨u₀, hu₀⟩ := h0b.2 u
        obtain ⟨v₀, hv₀⟩ := h1b.2 v
        refine ⟨Fin.cases u₀ (fun _ => v₀), Prod.ext ?_ ?_⟩
        · exact hu₀
        · exact hv₀
    -- Lift degreewise bijectivity to `DirectSum ℕ`
    have hcoeff : ∀ (f : X ⟶ Z) (a : bettiCohomology Z) (n : ℕ),
        bettiPull f a n = (TopCat.singularCohomologyMap (bettiMap f) n).hom (a n) := by
      intro f a n
      induction a using DirectSum.induction_on with
      | zero => simp
      | of m x =>
        rw [bettiPull_of]
        by_cases hmn : m = n
        · subst hmn; simp
        · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmn)]
      | add a b ha hb => simp [map_add, ha, hb]
    have hcoeffY : ∀ (f : Y ⟶ Z) (a : bettiCohomology Z) (n : ℕ),
        bettiPull f a n = (TopCat.singularCohomologyMap (bettiMap f) n).hom (a n) := by
      intro f a n
      induction a using DirectSum.induction_on with
      | zero => simp
      | of m x =>
        rw [bettiPull_of]
        by_cases hmn : m = n
        · subst hmn; simp
        · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmn)]
      | add a b ha hb => simp [map_add, ha, hb]
    refine ⟨fun a b hab => ?_, fun ⟨u, v⟩ => ?_⟩
    · apply DirectSum.ext
      intro n
      apply (hdeg n).1
      dsimp only at hab
      exact Prod.ext
        (by dsimp only; rw [← hcoeff i a n, ← hcoeff i b n]; exact congrArg (fun p => p.1 n) hab)
        (by dsimp only; rw [← hcoeffY j a n, ← hcoeffY j b n]; exact congrArg (fun p => p.2 n) hab)
    · let supp : Finset ℕ := u.support ∪ v.support
      let pre : ∀ n : ℕ, bettiNatPiece Z n := fun n =>
        ((hdeg n).2 (u n, v n)).choose
      have hpre : ∀ n, ((TopCat.singularCohomologyMap (bettiMap i) n).hom (pre n),
          (TopCat.singularCohomologyMap (bettiMap j) n).hom (pre n)) = (u n, v n) :=
        fun n => ((hdeg n).2 (u n, v n)).choose_spec
      refine ⟨∑ n ∈ supp, DirectSum.of (bettiNatPiece Z) n (pre n), Prod.ext ?_ ?_⟩
      · apply DirectSum.ext
        intro n
        rw [hcoeff i]
        have hsum : (∑ m ∈ supp, DirectSum.of (bettiNatPiece Z) m (pre m)) n =
            if n ∈ supp then pre n else 0 := by
          change (DirectSum.component ℚ ℕ (bettiNatPiece Z) n)
              (∑ m ∈ supp, DirectSum.of (bettiNatPiece Z) m (pre m)) = _
          rw [map_sum]
          by_cases hn : n ∈ supp
          · rw [ite_eq_left_iff.mpr (fun h => (h hn).elim), Finset.sum_eq_single n]
            · change DirectSum.of (bettiNatPiece Z) n (pre n) n = pre n
              rw [DirectSum.of_eq_same]
            · intro m _ hmn
              change DirectSum.of (bettiNatPiece Z) m (pre m) n = 0
              rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmn)]
            · intro h; exact (h hn).elim
          · rw [ite_eq_right_iff.mpr (fun h => (hn h).elim), Finset.sum_eq_zero]
            intro m hm
            have hmn : m ≠ n := fun h => hn (h ▸ hm)
            change DirectSum.of (bettiNatPiece Z) m (pre m) n = 0
            rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmn)]
        rw [hsum]
        by_cases hn : n ∈ supp
        · rw [ite_eq_left_iff.mpr (fun h => (h hn).elim)]; exact congrArg Prod.fst (hpre n)
        · rw [ite_eq_right_iff.mpr (fun h => (hn h).elim), map_zero]
          have hnu : n ∉ u.support := fun h => hn (Finset.mem_union_left _ h)
          exact (DFinsupp.notMem_support_iff.1 hnu).symm
      · apply DirectSum.ext
        intro n
        rw [hcoeffY j]
        have hsum : (∑ m ∈ supp, DirectSum.of (bettiNatPiece Z) m (pre m)) n =
            if n ∈ supp then pre n else 0 := by
          change (DirectSum.component ℚ ℕ (bettiNatPiece Z) n)
              (∑ m ∈ supp, DirectSum.of (bettiNatPiece Z) m (pre m)) = _
          rw [map_sum]
          by_cases hn : n ∈ supp
          · rw [ite_eq_left_iff.mpr (fun h => (h hn).elim), Finset.sum_eq_single n]
            · change DirectSum.of (bettiNatPiece Z) n (pre n) n = pre n
              rw [DirectSum.of_eq_same]
            · intro m _ hmn
              change DirectSum.of (bettiNatPiece Z) m (pre m) n = 0
              rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmn)]
            · intro h; exact (h hn).elim
          · rw [ite_eq_right_iff.mpr (fun h => (hn h).elim), Finset.sum_eq_zero]
            intro m hm
            have hmn : m ≠ n := fun h => hn (h ▸ hm)
            change DirectSum.of (bettiNatPiece Z) m (pre m) n = 0
            rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmn)]
        rw [hsum]
        by_cases hn : n ∈ supp
        · rw [ite_eq_left_iff.mpr (fun h => (h hn).elim)]; exact congrArg Prod.snd (hpre n)
        · rw [ite_eq_right_iff.mpr (fun h => (hn h).elim), map_zero]
          have hnv : n ∉ v.support := fun h => hn (Finset.mem_union_right _ h)
          exact (DFinsupp.notMem_support_iff.1 hnv).symm

/-- **Axiom (A2)**: the Betti first Chern class is compatible with pullbacks. -/
theorem betti_pullbackAxiom : bettiFirstChernClassData.PullbackAxiom := by
  intro X Y f L hL
  have : Smooth X.obj.hom := X.property.1
  have : AlgebraicGeometry.IsProjective X.obj.hom := bettiIsProjective X
  have : Smooth Y.obj.hom := Y.property.1
  have : AlgebraicGeometry.IsProjective Y.obj.hom := bettiIsProjective Y
  have : IsSeparated X.obj.hom := inferInstance
  have : IsSeparated Y.obj.hom := inferInstance
  have hSepX : X.obj.left.IsSeparated :=
    ⟨by rw [show terminal.from X.obj.left = X.obj.hom ≫ terminal.from _ from
      terminal.hom_ext _ _]; infer_instance⟩
  have hSepY : Y.obj.left.IsSeparated :=
    ⟨by rw [show terminal.from Y.obj.left = Y.obj.hom ≫ terminal.from _ from
      terminal.hom_ext _ _]; infer_instance⟩
  have hL_st : Stacks.SheafOfModules.IsInvertible Y.obj.left.presheaf
      Y.obj.left.ringCatSheaf.property L :=
    (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
      Y.obj.left.presheaf Y.obj.left.ringCatSheaf.property L).2 hL
  have hPL_st : Stacks.SheafOfModules.IsInvertible X.obj.left.presheaf
      X.obj.left.ringCatSheaf.property ((Scheme.Modules.pullback f.hom.left).obj L) :=
    (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
      X.obj.left.presheaf X.obj.left.ringCatSheaf.property
      ((Scheme.Modules.pullback f.hom.left).obj L)).2
      (isInvertible_pullback_obj _ L hL)
  -- Apply `analytic_pullback_chern_class` to `f.hom` and `toTauCetiInvertible L hL_st`
  let LY := toTauCetiInvertible L hL_st
  let LX := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.hom.left).obj LY
  obtain ⟨_, _, _, _, cX, cY, hcX_loc, hcY_loc, _, _, _, hrat_eq⟩ :=
    analytic_pullback_chern_class X.obj Y.obj f.hom LY
  -- Identify rationalized `cY` with `rationalAlgebraicLineBundleFirstChernClass Y hSepY LY`
  have hcY_eq : (integralCoefficientMap (bettiSpace Y) 2).hom
      ((cochainModelComparison ℤ (bettiSpace Y) 2).hom cY) =
      rationalAlgebraicLineBundleFirstChernClass Y.obj hSepY LY := by
    apply (rationalAlgebraicLineBundleFirstChernClass_gluing_existsUnique Y.obj hSepY LY).unique
    · intro n U d hclopen hpair hcover hrel i
      have := hrel i
      have hloc := hcY_loc (U i) (hclopen i) (d i)
      rw [← hloc]
      exact (integralCoefficientMap_cochainModelComparison_natural 2
        (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion Y.obj (U i)))) cY).symm
    · exact Classical.choose_spec
        (rationalAlgebraicLineBundleFirstChernClass_gluing_existsUnique Y.obj hSepY LY).exists
  -- Identify rationalized `cX` with `rationalAlgebraicLineBundleFirstChernClass X hSepX LX`
  have hcX_eq : (integralCoefficientMap (bettiSpace X) 2).hom
      ((cochainModelComparison ℤ (bettiSpace X) 2).hom cX) =
      rationalAlgebraicLineBundleFirstChernClass X.obj hSepX LX := by
    apply (rationalAlgebraicLineBundleFirstChernClass_gluing_existsUnique X.obj hSepX LX).unique
    · intro n U d hclopen hpair hcover hrel i
      have := hrel i
      have hloc := (hcX_loc (U i) (hclopen i) (d i)).1
      rw [← hloc]
      exact (integralCoefficientMap_cochainModelComparison_natural 2
        (TopCat.ofHom (Point.continuousMap (ComplexPoint.openInclusion X.obj (U i)))) cX).symm
    · exact Classical.choose_spec
        (rationalAlgebraicLineBundleFirstChernClass_gluing_existsUnique X.obj hSepX LX).exists
  have hpiece : (TopCat.singularCohomologyMap (bettiMap f) 2).hom (bettiC1OfSheaf Y L hL_st) =
      bettiC1OfSheaf X ((Scheme.Modules.pullback f.hom.left).obj L) hPL_st := by
    have hLX_eq : toTauCetiInvertible ((Scheme.Modules.pullback f.hom.left).obj L) hPL_st = LX := by
      apply ObjectProperty.FullSubcategory.ext
      rw [toTauCetiInvertible_obj]
      change (Scheme.Modules.pullback f.hom.left).obj L =
        (Scheme.Modules.pullback f.hom.left).obj (toTauCetiInvertible L hL_st).obj
      rw [toTauCetiInvertible_obj]
    rw [bettiC1OfSheaf_eq Y L hL_st hSepY, bettiC1OfSheaf_eq X _ hPL_st hSepX,
      hLX_eq, ← hcY_eq, ← hcX_eq]
    exact hrat_eq.symm
  -- Lift `hpiece` through `DirectSum.of` and `bettiUntwist`
  unfold picardClassOf Stacks.AlgebraicGeometry.Scheme.picardClass
  change tateTwistMap (L := ℚ) (bettiPull f).toLinearMap 1
      (bettiC1 Y (Stacks.SheafOfModules.picardClass _ _ L hL_st)) =
    bettiC1 X (Stacks.SheafOfModules.picardClass _ _
      ((Scheme.Modules.pullback f.hom.left).obj L) hPL_st)
  apply (bettiUntwist (bettiCohomology X) 1).injective
  rw [bettiUntwist_tateTwistMap, bettiUntwist_bettiC1, bettiUntwist_bettiC1,
    bettiC1Piece_picardClass, bettiC1Piece_picardClass]
  change bettiPull f (DirectSum.of (bettiNatPiece Y) 2 (bettiC1OfSheaf Y L hL_st)) = _
  rw [bettiPull_of, hpiece]

end HodgeAtoms.BettiWeil
