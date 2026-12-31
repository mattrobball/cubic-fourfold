module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.universal_stable_marked_curve
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.extra_mark_step
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.curve_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.degree_zero_three_point_family_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.standard_isomorphism
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.PointedPrestable
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace HodgeAtoms.Stack

/-- Every morphism between spectra of commutative rings is the spectrum of a ring
homomorphism, since `Spec` is fully faithful. -/
theorem exists_ringHom_specMap_eq {A K : Type u} [CommRing A] [CommRing K]
    (s : Spec (.of K) ⟶ Spec (.of A)) :
    ∃ f : A →+* K, s = Spec.map (CommRingCat.ofHom f) := by
  refine ⟨((AlgebraicGeometry.Spec.fullyFaithful.preimage s).unop).hom, ?_⟩
  have h := AlgebraicGeometry.Spec.fullyFaithful.map_preimage s
  simpa [AlgebraicGeometry.Scheme.Spec_map] using h.symm

/-- The three points `0, 1, ∞` of the projective line over a commutative ring. -/
noncomputable def projectiveLineThreePoints (A : Type u) [CommRing A] :
    Fin 3 → (Spec (.of A) ⟶ TauCeti.AlgebraicGeometry.projectiveLine A) :=
  ![polynomialPoint A (RingHom.id A) 0 0, polynomialPoint A (RingHom.id A) 0 1,
    infinitySection A]

/-- The projective line with markings `0, 1, ∞`, as a pointed prestable family over
`Spec A`, for any commutative ring `A`. Disjointness of the markings is checked in the two
standard charts: the point `0` does not lie in the second chart, the point `1` does, and
`∞` does not lie in the first chart. -/
noncomputable def projectiveLineThreePointFamily (A : Type u) [CommRing A] :
    PointedPrestableFamily (Spec (.of A)) 3 :=
  PointedPrestableFamily.ofSmooth (TauCeti.AlgebraicGeometry.projectiveLine A ↘ Spec (.of A))
    (projectiveLineThreePoints A)
    (fun i => by fin_cases i <;> simp [projectiveLineThreePoints, polynomialPoint_over,
      infinitySection_over])
    (fun i j hij => by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      have hxi : ∀ (k : Fin 3) (z : Spec (.of A)),
          (TauCeti.AlgebraicGeometry.projectiveLine A ↘ Spec (.of A))
            (projectiveLineThreePoints A k z) = z := by
        intro k z
        have hk : projectiveLineThreePoints A k ≫
            (TauCeti.AlgebraicGeometry.projectiveLine A ↘ Spec (.of A)) = 𝟙 _ := by
          fin_cases k <;> simp [projectiveLineThreePoints, polynomialPoint_over,
            infinitySection_over]
        have h2 : (projectiveLineThreePoints A k ≫
            (TauCeti.AlgebraicGeometry.projectiveLine A ↘ Spec (.of A))) z =
            (𝟙 (Spec (.of A))) z := by rw [hk]
        simpa [Scheme.Hom.comp_apply] using h2
      have hxy : y = x := by
        calc y = (TauCeti.AlgebraicGeometry.projectiveLine A ↘ Spec (.of A))
              (projectiveLineThreePoints A j y) := (hxi j y).symm
          _ = (TauCeti.AlgebraicGeometry.projectiveLine A ↘ Spec (.of A))
              (projectiveLineThreePoints A i x) := congrArg _ hy
          _ = x := hxi i x
      subst hxy
      have m0 (z : Spec (.of A)) : polynomialPoint A (RingHom.id A) 0 0 z ∉
          Set.range (polynomialChartι A 1) := fun h ↦
        (polynomialPoint_mem_range_polynomialChartι_iff_of_ne A _ zero_ne_one 0 z).1 h
          z.asIdeal.zero_mem
      have m1 (z : Spec (.of A)) : polynomialPoint A (RingHom.id A) 0 1 z ∈
          Set.range (polynomialChartι A 1) :=
        (polynomialPoint_mem_range_polynomialChartι_iff_of_ne A _ zero_ne_one 1 z).2
          (z.asIdeal.ne_top_iff_one.1 z.isPrime.ne_top)
      fin_cases i <;> fin_cases j <;> simp only [projectiveLineThreePoints] at hy <;>
        first
          | exact absurd rfl hij
          | exact m0 y (hy ▸ m1 y)
          | exact infinitySection_notMem_range_polynomialChartι A y
              (hy ▸ polynomialPoint_mem_range_polynomialChartι A _ 0 _ y))

/-- The structure morphism of the projective line over any commutative ring has genus
zero: every geometric fibre is a projective line over an algebraically closed field, whose
first cohomology vanishes, transported along the fibre isomorphism. -/
theorem genusZero_projectiveLineStruct (A : Type u) [CommRing A] :
    Stack.GenusZero (TauCeti.AlgebraicGeometry.projectiveLine A ↘ Spec (.of A)) := by
  have key : ∀ {Y Y' : Scheme.{u}} (e : Y ≅ Y'),
      Subsingleton (Cohomology (SheafOfModules.unit Y'.ringCatSheaf) 1) →
        Subsingleton (Cohomology (SheafOfModules.unit Y.ringCatSheaf) 1) := by
    intro Y Y' e hY'
    have htop : e.hom.opensRange = ⊤ := Scheme.Hom.opensRange_of_isIso e.hom
    have h1 : Subsingleton (cohomologyOn (SheafOfModules.unit Y'.ringCatSheaf) 1
        e.hom.opensRange) := by
      rw [htop]
      let i := cohomologyOnTopIso (SheafOfModules.unit Y'.ringCatSheaf) 1
      exact i.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr hY'
    let i2 := Scheme.Modules.cohomologyOnOpensRangeIso e.hom
      (SheafOfModules.unit Y'.ringCatSheaf) 1
    have h2 : Subsingleton (Cohomology
        (Scheme.Modules.restrict (SheafOfModules.unit Y'.ringCatSheaf) e.hom) 1) :=
      i2.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp h1
    let i3 := (cohomologyFunctor Y 1).mapIso (Scheme.Modules.restrictUnitIso e.hom)
    exact i3.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp h2
  intro K _ _ s
  obtain ⟨f, hf⟩ := exists_ringHom_specMap_eq s
  letI := f.toAlgebra
  have hfA : algebraMap A K = f := RingHom.algebraMap_toAlgebra f
  have hiso : pullback (TauCeti.AlgebraicGeometry.projectiveLine A ↘ Spec (.of A)) s ≅ TauCeti.AlgebraicGeometry.projectiveLine K := by
    rw [hf, ← hfA]
    exact PointedPrestableFamily.pullbackIsoProjectiveLine
      (projectiveLineThreePointFamily A) (Iso.refl _) (Category.id_comp _)
  exact key hiso ((Scheme.Modules.cohomologyBaseLinearEquivOfIso K
    (InvertibleSheaf.trivialObjIsoUnit (projectiveLine K)) 1).toEquiv.subsingleton_congr.mp
      (projectiveLine.subsingleton_cohomology_one_trivial K))

/-- The structure morphism of the three-pointed projective line over any commutative
ring has genus zero: it is the genus-zero structure morphism of the projective line, since
the family is built from it by `PointedPrestableFamily.ofSmooth`. -/
@[blueprint "HodgeAtoms.Stack.genusZero_projectiveLineThreePointFamily"]
theorem genusZero_projectiveLineThreePointFamily (A : Type u) [CommRing A] :
    Stack.GenusZero (projectiveLineThreePointFamily A).toBase := by
  show GenusZero (projectiveLineThreePointFamily A).toBase
  simp only [projectiveLineThreePointFamily, PointedPrestableFamily.ofSmooth_toBase]
  exact genusZero_projectiveLineStruct _

/-- Every geometric fibre of the pullback of the three-pointed projective line along any
morphism to `Spec A` has stable dual graph: the fibre is a projective line over an
algebraically closed field with three markings. -/
theorem dualGraph_isStable_pullback_three {A : Type u} [CommRing A] {W : Scheme.{u}}
    (g : W ⟶ Spec (.of A)) (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ W) :
    ((projectiveLineThreePointFamily A).pullback (x ≫ g)).dualGraph.IsStable := by
  obtain ⟨f, hf⟩ := exists_ringHom_specMap_eq (x ≫ g)
  letI := f.toAlgebra
  have hfA : algebraMap A Ω = f := RingHom.algebraMap_toAlgebra f
  haveI : IsSepClosed Ω := inferInstance
  rw [hf, ← hfA]
  exact (PointedPrestableFamily.isStable_dualGraph_iff_of_iso_projectiveLine _
    (PointedPrestableFamily.pullbackIsoProjectiveLine (projectiveLineThreePointFamily A)
      (Iso.refl _) (Category.id_comp _))
    (PointedPrestableFamily.pullbackIsoProjectiveLine_hom_comp
      (projectiveLineThreePointFamily A) (Iso.refl _)
      (Category.id_comp _))).mpr le_rfl

/-- A stable genus-zero three-pointed map to a target isomorphic to the base has a smooth
curve, over any commutative ring. -/
theorem smooth_curve_of_isIso_target_gen
    {V T : Scheme.{u}} {q : V ⟶ T} [IsIso q]
    (F : PrestableMap q 3) (hG : GenusZero F.curve.toBase) (hF : F.IsStableMap) :
    Smooth F.curve.toBase := by
  have hc : F = PrestableMap.const F.curve (inv q) (IsIso.inv_hom_id q) := by
    obtain ⟨curve, map, w⟩ := F
    have h2 : map = curve.toBase ≫ inv q := by rw [← w, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
    subst h2
    rfl
  rw [hc] at hF
  exact HodgeAtoms.degreeZero_threePoint_family_smooth _ hG
    ((PrestableMap.isStableMap_const_iff _ _ _).mp hF)

/-- Two stable genus-zero three-pointed maps to a target isomorphic to the base are
isomorphic, over any commutative ring: both curves are isomorphic to the projective line
over the base, carrying the markings to `0, 1, ∞`. -/
theorem nonempty_iso_of_isIso_target_gen {A : Type u} [CommRing A]
    {V T : Scheme.{u}} {q : V ⟶ T} [IsIso q]
    (g : T ⟶ Spec (.of A)) (F G : PrestableMap q 3) (hG : GenusZero F.curve.toBase)
    (hF : F.IsStableMap) (hG' : GenusZero G.curve.toBase) (hF' : G.IsStableMap) :
    Nonempty (F ≅ G) := by
  have := smooth_curve_of_isIso_target_gen F hG hF
  have := smooth_curve_of_isIso_target_gen G hG' hF'
  obtain ⟨φ, hφ, h0, h1, h2⟩ := HodgeAtoms.exists_iso_projectiveLine (A := A) F.curve hG g
  obtain ⟨ψ, hψ, k0, k1, k2⟩ := HodgeAtoms.exists_iso_projectiveLine (A := A) G.curve hG' g
  have hm : ∀ i, F.curve.marking i ≫ φ.hom = G.curve.marking i ≫ ψ.hom := by
    intro i
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc]
      fin_cases i
      · exact h0.trans k0.symm
      · exact h1.trans k1.symm
      · exact h2.trans k2.symm
    · rw [Category.assoc, Category.assoc, hφ, hψ, F.curve.marking_comp_toBase,
        G.curve.marking_comp_toBase]
  have hb : (φ ≪≫ ψ.symm).hom ≫ G.curve.toBase = F.curve.toBase := by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← hψ, Iso.inv_hom_id_assoc, hφ]
  refine ⟨PrestableMap.isoMk (PointedPrestableFamily.isoMk (φ ≪≫ ψ.symm) hb fun i => ?_) ?_⟩
  · rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, hm, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  · rw [← cancel_mono q, Category.assoc, G.w, F.w]
    exact (congrArg (· ≫ G.curve.toBase) (PointedPrestableFamily.isoMk_hom_hom _ _ _)).trans hb

/-- Two isomorphisms between stable genus-zero three-pointed maps to a target isomorphic to
the base are equal, over any commutative ring, by uniqueness of the isomorphism with the
projective line carrying the markings to `0, 1, ∞`. -/
theorem iso_eq_of_isIso_target_gen {A : Type u} [CommRing A]
    {V T : Scheme.{u}} {q : V ⟶ T} [IsIso q]
    (g : T ⟶ Spec (.of A)) (F G : PrestableMap q 3) (hG : GenusZero F.curve.toBase)
    (hF : F.IsStableMap) (hG' : GenusZero G.curve.toBase) (hF' : G.IsStableMap)
    (a b : F ≅ G) : a = b := by
  have := smooth_curve_of_isIso_target_gen F hG hF
  have := smooth_curve_of_isIso_target_gen G hG' hF'
  obtain ⟨ψ, hψ, k0, k1, k2⟩ := HodgeAtoms.exists_iso_projectiveLine (A := A) G.curve hG' g
  let t (c : F ≅ G) : F.curve.total ≅ G.curve.total :=
    { hom := c.hom.curve.hom
      inv := c.inv.curve.hom
      hom_inv_id := by
        simpa only [PrestableMap.comp_curve, PointedPrestableFamily.comp_hom,
          PrestableMap.id_curve, PointedPrestableFamily.id_hom] using
          congrArg (fun f => f.curve.hom) c.hom_inv_id
      inv_hom_id := by
        simpa only [PrestableMap.comp_curve, PointedPrestableFamily.comp_hom,
          PrestableMap.id_curve, PointedPrestableFamily.id_hom] using
          congrArg (fun f => f.curve.hom) c.inv_hom_id }
  have tb (c : F ≅ G) : (t c).hom ≫ G.curve.toBase = F.curve.toBase := c.hom.curve.hom_comp_toBase
  have tm (c : F ≅ G) (i : Fin 3) : F.curve.marking i ≫ (t c).hom = G.curve.marking i :=
    c.hom.curve.marking_comp_hom i
  have pb (c : F ≅ G) : (t c ≪≫ ψ).hom ≫ pullback.snd _ _ = F.curve.toBase := by
    rw [Iso.trans_hom, Category.assoc, hψ, tb]
  have pm (c : F ≅ G) (i : Fin 3) : F.curve.marking i ≫ (t c ≪≫ ψ).hom ≫ pullback.fst _ _ =
      G.curve.marking i ≫ ψ.hom ≫ pullback.fst _ _ := by
    rw [Iso.trans_hom, Category.assoc, reassoc_of% (tm c i)]
  have key := HodgeAtoms.iso_projectiveLine_unique (A := A) F.curve g (t a ≪≫ ψ) (t b ≪≫ ψ)
    (pb a) ((pm a 0).trans k0) ((pm a 1).trans k1) ((pm a 2).trans k2)
    (pb b) ((pm b 0).trans k0) ((pm b 1).trans k1) ((pm b 2).trans k2)
  have h : (t a).hom = (t b).hom := by
    have h' := congrArg Iso.hom key
    rw [Iso.trans_hom, Iso.trans_hom] at h'
    exact (cancel_mono ψ.hom).mp h'
  exact Iso.ext (PrestableMap.hom_ext (PointedPrestableFamily.hom_ext h))

/-- The moduli scheme of stable three-pointed genus-zero curves over `Spec ℤ` exists: it is
`Spec ℤ` itself, with universal family the projective line with markings `0, 1, ∞`, because
every stable three-pointed genus-zero family over any test scheme is uniquely isomorphic to
the constant projective line family. -/
theorem exists_universalStableMarkedCurve_three_specZ :
    ∃ M : Over (Spec (CommRingCat.of (ULift.{u} ℤ))),
      LocallyOfFinitePresentation M.hom ∧ Nonempty (universalStableMarkedCurve M 3) := by
  let Z : Scheme.{u} := Spec (CommRingCat.of (ULift.{u} ℤ))
  let M0 : Over Z := Over.mk (𝟙 Z)
  let P3 := projectiveLineThreePointFamily (ULift.{u} ℤ)
  have hgenus3 : GenusZero P3.toBase := by
    show GenusZero (projectiveLineThreePointFamily (ULift.{u} ℤ)).toBase
    simp only [projectiveLineThreePointFamily, PointedPrestableFamily.ofSmooth_toBase]
    exact genusZero_projectiveLineStruct _
  let σ0 : Z ⟶ pullback (𝟙 Z) (𝟙 Z) := pullback.lift (𝟙 Z) (𝟙 Z) (by simp)
  let F0 : PrestableMap (pullback.snd (𝟙 Z) (𝟙 Z)) 3 :=
    PrestableMap.const P3 σ0 (pullback.lift_snd _ _ _)
  have hF0stable : F0.IsStableMap := by
    rw [PrestableMap.isStableMap_const_iff]
    intro Ω _ _ x
    simpa using dualGraph_isStable_pullback_three (A := ULift.{u} ℤ) (𝟙 Z) Ω x
  have key : ∀ (T : Over Z) (v : (stableMapSlicePseudofunctor (𝟙 Z) 3).obj ⟨op T⟩) (a : T ⟶ M0),
      ∃ (R : PrestableMap (pullback.snd (𝟙 Z) T.hom) 3)
        (hRgen : GenusZero R.curve.toBase) (hRst : R.IsStableMap),
        (((stableMapSlicePseudofunctor (𝟙 Z) 3).map a.op.toLoc).toFunctor.obj
            ⟨⟨⟨F0, hgenus3⟩⟩, hF0stable⟩).obj.of.obj = R ∧
          Nonempty (v.obj.of.obj ≅ R) ∧
          ∀ φ1 φ2 : v.obj.of.obj ≅ R, φ1 = φ2 := by
    intro T v a
    let R : PrestableMap (pullback.snd (𝟙 Z) T.hom) 3 :=
      (F0.pullback a.left).postcomp
        (pullback.map (pullback.snd (𝟙 Z) (𝟙 Z)) a.left (𝟙 Z) T.hom
          (pullback.fst (𝟙 Z) (𝟙 Z)) (𝟙 T.left) (𝟙 Z) (by rw [pullback.condition])
          ((Over.w a).trans (Category.id_comp _).symm))
        (by simp only [pullback.map, pullback.lift_snd]; exact Category.comp_id _)
    have hRgen : GenusZero R.curve.toBase :=
      GenusZero.of_isPullback (IsPullback.of_hasPullback P3.toBase a.left) hgenus3
    have hRst : R.IsStableMap :=
      (PrestableMap.isStableMap_postcomp_iff _ _ _).mpr (hF0stable.pullback a.left)
    have hobj : (((stableMapSlicePseudofunctor (𝟙 Z) 3).map a.op.toLoc).toFunctor.obj
          ⟨⟨⟨F0, hgenus3⟩⟩, hF0stable⟩).obj.of.obj = R := by
      haveI := stableMapObjectProperty_isClosed (𝟙 Z) 3
      have e1 := congrArg (fun Y : MarkedMapObject (𝟙 Z) T.hom 3 => Y.of.obj)
        (Pseudofunctor.ObjectProperty.map_obj_obj (stableMapObjectProperty (𝟙 Z) 3)
          a.op.toLoc ⟨⟨⟨F0, hgenus3⟩⟩, hF0stable⟩)
      rw [markedMapSlicePseudofunctor_map_obj] at e1
      exact e1
    refine ⟨R, hRgen, hRst, hobj, ?_, ?_⟩
    · exact nonempty_iso_of_isIso_target_gen (A := ULift.{u} ℤ) T.hom
        v.obj.of.obj R v.obj.of.property
        (stableMapObjectProperty_prop_iff.mp v.property) hRgen hRst
    · intro φ1 φ2
      exact iso_eq_of_isIso_target_gen (A := ULift.{u} ℤ) T.hom
        v.obj.of.obj R v.obj.of.property
        (stableMapObjectProperty_prop_iff.mp v.property) hRgen hRst φ1 φ2
  let UZ : universalStableMarkedCurve M0 3 :=
    { family := ⟨⟨⟨F0, hgenus3⟩⟩, hF0stable⟩
      existsUnique_classifyingMap := fun T v => by
        let a0 : T ⟶ M0 := Over.homMk T.hom (Category.comp_id _)
        obtain ⟨R, hRgen, hRst, hobj, ⟨eR⟩, -⟩ := key T v a0
        refine ⟨a0, ⟨?_⟩, ?_⟩
        · exact ObjectProperty.isoMk _ (Core.isoMk (ObjectProperty.isoMk _
            (hobj.symm ▸ prestableMap_isoMk_of_mono (G := R) (prestableCurveIsoOfIso eR))))
        · intro a _
          have hleft : a.left = T.hom := by
            have h := Over.w a
            rw [show M0.hom = 𝟙 Z from rfl] at h
            exact (Category.comp_id _).symm.trans h
          calc a = Over.homMk a.left (Over.w a) := (Over.homMk_eta a (Over.w a)).symm
            _ = Over.homMk T.hom (Over.w a0) := by congr 1
            _ = a0 := Over.homMk_eta a0 (Over.w a0)
      subsingleton_pullbackIso := fun T v a => ⟨fun e1 e2 => by
        obtain ⟨R, hRgen, hRst, hobj, -, huniq⟩ := key T v a
        let φ1 : v.obj.of.obj ≅ R :=
          ((ObjectProperty.ι _).mapIso e1.hom.hom.iso) ≪≫ eqToIso hobj
        let φ2 : v.obj.of.obj ≅ R :=
          ((ObjectProperty.ι _).mapIso e2.hom.hom.iso) ≪≫ eqToIso hobj
        have hφ := by
          have h := congrArg Iso.hom (huniq φ1 φ2)
          rw [Iso.trans_hom, Iso.trans_hom] at h
          exact (cancel_mono (eqToHom hobj)).mp h
        exact Iso.ext (ObjectProperty.hom_ext _ (Core.hom_ext (ObjectProperty.hom_ext _ hφ)))⟩ }
  refine ⟨M0, ?_, ⟨UZ⟩⟩
  show LocallyOfFinitePresentation (𝟙 Z)
  infer_instance

/-- By induction from the three-pointed case using the extra-mark step, the moduli scheme of
stable genus-zero `r`-marked curves over `Spec ℤ` exists and is locally of finite
presentation over `Spec ℤ` for every `r ≥ 3`. -/
theorem exists_universalStableMarkedCurve_specZ (r : ℕ) (hr : 3 ≤ r) :
    ∃ M : Over (Spec (CommRingCat.of (ULift.{u} ℤ))),
      LocallyOfFinitePresentation M.hom ∧ Nonempty (universalStableMarkedCurve M r) := by
  induction r, hr using Nat.le_induction with
  | base => exact exists_universalStableMarkedCurve_three_specZ
  | succ k hk ih =>
    obtain ⟨M, hM, ⟨U⟩⟩ := ih
    haveI := hM
    obtain ⟨M', hM', ⟨U'⟩⟩ := exists_universalStableMarkedCurve_succ hk M U
    exact ⟨M', hM', ⟨U'⟩⟩

end HodgeAtoms.Stack
