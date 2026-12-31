module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.line_pointed_family
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import Mathlib.Data.Fin.VecNotation
import TauCeti.AlgebraicGeometry.Curves.StableMaps.ProjectiveLine

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A morphism from the projective line over `Spec A` to a smooth projective complex variety `V`,
with two marked sections `[1 : xj]` and `[yi : yj]`, packaged as a genus-zero two-marked
prestable map to `V ×_Spec C Spec A` over `Spec A`. -/
noncomputable def p1LineMarkedMap
    (V : SmoothProjectiveComplexVariety)
    {A : Type} [CommRing A] [Algebra ℂ A]
    (lV : ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A)) ⟶ V.scheme)
    (hlV_base : lV ≫ V.structureMap =
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (xj yi yj : A) (d : Aˣ) (hd : (d : A) = yj - xj * yi) :
    HodgeAtoms.Stack.MarkedMapObject V.structureMap
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) 2 :=
  let sA : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ℂ) :=
    Spec.map (CommRingCat.ofHom (algebraMap ℂ A))
  let P : TauCeti.AlgebraicGeometry.PointedPrestableFamily
      (Spec (CommRingCat.of A)) 2 :=
    p1TwoMarkedFamily xj yi yj d hd
  have hp : P.total = ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A)) :=
    p1TwoMarkedFamily_total xj yi yj d hd
  have hcast_all : ∀ {X Y Z : Scheme.{0}} (h : X = Y) (f : Y ⟶ Z),
      eqToHom h ≫ f = h.symm ▸ f := by
    intro X Y Z h f
    cases h
    simp
  have hcast : eqToHom hp ≫
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) =
      hp.symm ▸ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) :=
    hcast_all hp _
  have hbase_eq : eqToHom hp ≫
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) = P.toBase :=
    hcast.trans (p1TwoMarkedFamily_toBase xj yi yj d hd).symm
  have hcomp : (eqToHom hp ≫ lV) ≫ V.structureMap = P.toBase ≫ sA := by
    calc
      (eqToHom hp ≫ lV) ≫ V.structureMap
          = eqToHom hp ≫ (lV ≫ V.structureMap) := by rw [Category.assoc]
      _ = eqToHom hp ≫ (ProjectiveSpace.toBase (Fin 2)
            (Spec (CommRingCat.of A)) ≫ sA) := by rw [hlV_base]
      _ = (eqToHom hp ≫ ProjectiveSpace.toBase (Fin 2)
            (Spec (CommRingCat.of A))) ≫ sA := by rw [Category.assoc]
      _ = P.toBase ≫ sA := by rw [hbase_eq]
  let F : TauCeti.AlgebraicGeometry.PrestableMap
      (pullback.snd V.structureMap sA) 2 :=
    { curve := P
      map := pullback.lift (eqToHom hp ≫ lV) P.toBase hcomp
      w := pullback.lift_snd _ _ _ }
  have hgenus : HodgeAtoms.Stack.GenusZero F.curve.toBase := by
    have hgenus_aux : ∀ {X : Scheme.{0}} (h : X =
        ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A))),
        HodgeAtoms.Stack.GenusZero (eqToHom h ≫
          ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) := by
      intro X h
      cases h
      simpa using p1_genusZero A
    have hPbase : F.curve.toBase = P.toBase := rfl
    rw [hPbase, ← hbase_eq]
    exact hgenus_aux hp
  ⟨⟨F, hgenus⟩⟩

/-- The underlying curve of `p1LineMarkedMap` is `p1TwoMarkedFamily`. -/
theorem p1LineMarkedMap_curve
    (V : SmoothProjectiveComplexVariety)
    {A : Type} [CommRing A] [Algebra ℂ A]
    (lV : ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A)) ⟶ V.scheme)
    (hlV_base : lV ≫ V.structureMap =
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (xj yi yj : A) (d : Aˣ) (hd : (d : A) = yj - xj * yi) :
    (p1LineMarkedMap V lV hlV_base xj yi yj d hd).of.obj.curve =
      p1TwoMarkedFamily xj yi yj d hd := by
  dsimp only [p1LineMarkedMap]

/-- Projecting the map of `p1LineMarkedMap` to the target gives `lV`, after transporting
along the curve identification. -/
theorem p1LineMarkedMap_map_fst
    (V : SmoothProjectiveComplexVariety)
    {A : Type} [CommRing A] [Algebra ℂ A]
    (lV : ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A)) ⟶ V.scheme)
    (hlV_base : lV ≫ V.structureMap =
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (xj yi yj : A) (d : Aˣ) (hd : (d : A) = yj - xj * yi) :
    (p1LineMarkedMap V lV hlV_base xj yi yj d hd).of.obj.map ≫
        pullback.fst V.structureMap
          (Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) =
      eqToHom (congrArg TauCeti.AlgebraicGeometry.PointedPrestableFamily.total
          (p1LineMarkedMap_curve V lV hlV_base xj yi yj d hd)) ≫
        eqToHom (p1TwoMarkedFamily_total xj yi yj d hd) ≫ lV := by
  dsimp only [p1LineMarkedMap]
  rw [pullback.lift_fst]
  rfl


/-- The structure morphism of the curve of `p1LineMarkedMap`, after transporting along the
curve identification, is that of `p1TwoMarkedFamily`. -/
theorem p1LineMarkedMap_toBase
    (V : SmoothProjectiveComplexVariety)
    {A : Type} [CommRing A] [Algebra ℂ A]
    (lV : ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A)) ⟶ V.scheme)
    (hlV_base : lV ≫ V.structureMap =
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (xj yi yj : A) (d : Aˣ) (hd : (d : A) = yj - xj * yi) :
    (p1LineMarkedMap V lV hlV_base xj yi yj d hd).of.obj.curve.toBase =
      eqToHom (congrArg TauCeti.AlgebraicGeometry.PointedPrestableFamily.total
          (p1LineMarkedMap_curve V lV hlV_base xj yi yj d hd)) ≫
        (p1TwoMarkedFamily xj yi yj d hd).toBase := by
  dsimp only [p1LineMarkedMap]
  rfl

/-- The zeroth marking of `p1LineMarkedMap`, after transporting along the curve
identification, is the zeroth marking of `p1TwoMarkedFamily`. -/
theorem p1LineMarkedMap_marking_zero
    (V : SmoothProjectiveComplexVariety)
    {A : Type} [CommRing A] [Algebra ℂ A]
    (lV : ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A)) ⟶ V.scheme)
    (hlV_base : lV ≫ V.structureMap =
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (xj yi yj : A) (d : Aˣ) (hd : (d : A) = yj - xj * yi) :
    (p1LineMarkedMap V lV hlV_base xj yi yj d hd).of.obj.curve.marking 0 ≫
        eqToHom (congrArg TauCeti.AlgebraicGeometry.PointedPrestableFamily.total
          (p1LineMarkedMap_curve V lV hlV_base xj yi yj d hd)) =
      (p1TwoMarkedFamily xj yi yj d hd).marking 0 := by
  dsimp only [p1LineMarkedMap]
  rfl

/-- The first marking of `p1LineMarkedMap`, after transporting along the curve
identification, is the first marking of `p1TwoMarkedFamily`. -/
theorem p1LineMarkedMap_marking_one
    (V : SmoothProjectiveComplexVariety)
    {A : Type} [CommRing A] [Algebra ℂ A]
    (lV : ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A)) ⟶ V.scheme)
    (hlV_base : lV ≫ V.structureMap =
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (xj yi yj : A) (d : Aˣ) (hd : (d : A) = yj - xj * yi) :
    (p1LineMarkedMap V lV hlV_base xj yi yj d hd).of.obj.curve.marking 1 ≫
        eqToHom (congrArg TauCeti.AlgebraicGeometry.PointedPrestableFamily.total
          (p1LineMarkedMap_curve V lV hlV_base xj yi yj d hd)) =
      (p1TwoMarkedFamily xj yi yj d hd).marking 1 := by
  dsimp only [p1LineMarkedMap]
  rfl


/-- The two-marked line map `p1LineMarkedMap` is stable. -/
theorem p1LineMarkedMap_isStable
    (V : SmoothProjectiveComplexVariety)
    (iP5 : V.scheme ⟶ ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ)))
    (hiP5 : iP5 ≫ ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) = V.structureMap)
    {A : Type} [CommRing A] [Algebra ℂ A]
    (x y : Fin 6 → A) (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
    (i j : Fin 6) (hxi : x i = 1) (d : Aˣ) (hd : (d : A) = y j - x j * y i)
    (lV : ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A)) ⟶ V.scheme)
    (hlV_base : lV ≫ V.structureMap =
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (h0 : projectiveCoordinatePoint (R := A) (![1, x j] : Fin 2 → A)
        (by
          have h1 : (1 : A) ∈ Ideal.span (Set.range (![1, x j] : Fin 2 → A)) :=
            Ideal.subset_span ⟨0, by simp⟩
          exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one) ≫ lV ≫ iP5 =
      projectiveCoordinatePoint (R := ℂ) x hx)
    (h1 : projectiveCoordinatePoint (R := A) (![y i, y j] : Fin 2 → A)
        (by
          have h1 : (y j) ∈ Ideal.span (Set.range (![y i, y j] : Fin 2 → A)) :=
            Ideal.subset_span ⟨1, by simp⟩
          have h2 : (y i) ∈ Ideal.span (Set.range (![y i, y j] : Fin 2 → A)) :=
            Ideal.subset_span ⟨0, by simp⟩
          have hdmem : (d : A) ∈ Ideal.span (Set.range (![y i, y j] : Fin 2 → A)) := by
            have h : (d : A) = (-x j) * y i + y j := by rw [hd]; ring
            rw [h]
            exact Ideal.add_mem _ (Ideal.mul_mem_left _ (-x j) h2) h1
          exact Ideal.eq_top_of_isUnit_mem _ hdmem (Units.isUnit d)) ≫ lV ≫ iP5 =
      projectiveCoordinatePoint (R := ℂ) y hy) :
    (HodgeAtoms.Stack.stableMapObjectProperty V.structureMap 2).prop
      ⟨Opposite.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ A))))⟩
      (p1LineMarkedMap V lV hlV_base (x j) (y i) (y j) d hd) := by
  classical
  let sA : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ℂ) :=
    Spec.map (CommRingCat.ofHom (algebraMap ℂ A))
  let P : TauCeti.AlgebraicGeometry.PointedPrestableFamily
      (Spec (CommRingCat.of A)) 2 :=
    p1TwoMarkedFamily (x j) (y i) (y j) d hd
  have hp : P.total = ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A)) :=
    p1TwoMarkedFamily_total (x j) (y i) (y j) d hd
  have hcast_all : ∀ {X Y Z : Scheme.{0}} (h : X = Y) (f : Y ⟶ Z),
      eqToHom h ≫ f = h.symm ▸ f := by
    intro X Y Z h f
    cases h
    simp
  have hcast : eqToHom hp ≫
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) =
      hp.symm ▸ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) :=
    hcast_all hp _
  have hbase_eq : eqToHom hp ≫
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) = P.toBase :=
    hcast.trans (p1TwoMarkedFamily_toBase (x j) (y i) (y j) d hd).symm
  have hcomp : (eqToHom hp ≫ lV) ≫ V.structureMap = P.toBase ≫ sA := by
    calc
      (eqToHom hp ≫ lV) ≫ V.structureMap
          = eqToHom hp ≫ (lV ≫ V.structureMap) := by rw [Category.assoc]
      _ = eqToHom hp ≫ (ProjectiveSpace.toBase (Fin 2)
            (Spec (CommRingCat.of A)) ≫ sA) := by rw [hlV_base]
      _ = (eqToHom hp ≫ ProjectiveSpace.toBase (Fin 2)
            (Spec (CommRingCat.of A))) ≫ sA := by rw [Category.assoc]
      _ = P.toBase ≫ sA := by rw [hbase_eq]
  let F0 : TauCeti.AlgebraicGeometry.PrestableMap
      (pullback.snd V.structureMap sA) 2 :=
    { curve := P
      map := pullback.lift (eqToHom hp ≫ lV) P.toBase hcomp
      w := pullback.lift_snd _ _ _ }
  have hF0 : (p1LineMarkedMap V lV hlV_base (x j) (y i) (y j) d hd).of.obj = F0 := rfl
  have hiff : (HodgeAtoms.Stack.stableMapObjectProperty V.structureMap 2).prop
      ⟨Opposite.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ A))))⟩
      (p1LineMarkedMap V lV hlV_base (x j) (y i) (y j) d hd) ↔
      TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap
        (p1LineMarkedMap V lV hlV_base (x j) (y i) (y j) d hd).of.obj :=
    HodgeAtoms.Stack.stableMapObjectProperty_prop_iff
  refine hiff.mpr ?_
  change TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap F0
  let eP : P.total ≅ TauCeti.AlgebraicGeometry.projectiveLine A :=
    eqToIso hp ≪≫ p1IsoProjectiveLine A
  have he : eP.hom ≫
      (TauCeti.AlgebraicGeometry.projectiveLine A ↘ Spec (CommRingCat.of A)) =
      F0.curve.toBase := by
    rw [Iso.trans_hom, Category.assoc, p1IsoProjectiveLine_hom_over A]
    change eqToHom hp ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) =
      F0.curve.toBase
    exact hbase_eq
  refine (TauCeti.AlgebraicGeometry.PrestableMap.isStableMap_iff_of_iso_projectiveLine
    (F := F0) eP he).mpr ?_
  intro Ω _ _ t hsub
  exfalso
  obtain ⟨φ, rfl⟩ : ∃ φ : A →+* Ω, Spec.map (CommRingCat.ofHom φ) = t :=
    ⟨(Spec.preimage t).hom, by simp⟩
  let t : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom φ)
  letI : Algebra A Ω := φ.toAlgebra
  letI : Algebra ℂ Ω := (φ.comp (algebraMap ℂ A)).toAlgebra
  let φC : A →ₐ[ℂ] Ω :=
    { toRingHom := φ, commutes' := fun _ => rfl }
  let xΩ : Fin 6 → Ω := fun k => φ (x k)
  let yΩ : Fin 6 → Ω := fun k => φ (y k)
  have hxΩ : Ideal.span (Set.range xΩ) = ⊤ := by
    have h := ideal_span_range_algHom_eq_top (R := ℂ) (f := φC) (x := x) hx
    simpa [xΩ, φC] using h
  have hyΩ : Ideal.span (Set.range yΩ) = ⊤ := by
    have h := ideal_span_range_algHom_eq_top (R := ℂ) (f := φC) (x := y) hy
    simpa [yΩ, φC] using h
  have hunit_ne : algebraMap A Ω (d : A) ≠ 0 := by
    have hdu : IsUnit (algebraMap A Ω (d : A)) :=
      d.isUnit.map (algebraMap A Ω).toMonoidHom
    obtain ⟨u, hu⟩ := hdu
    rw [← hu]
    exact u.ne_zero
  have hji : j ≠ i := by
    intro hji
    apply hunit_ne
    have hd0 : (d : A) = 0 := by
      rw [hd, hji, hxi]
      ring
    rw [hd0, map_zero]
  let q : pullback V.structureMap sA ⟶ Spec (CommRingCat.of A) :=
    pullback.snd V.structureMap sA
  have hq_snd : pullback.snd q t =
      pullback.snd (pullback.snd V.structureMap sA) t := rfl
  let Proj6 : Scheme.{0} :=
    Proj (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ))
  let prΩ : ProjectiveSpace (Fin 6) (Spec (CommRingCat.of Ω)) ⟶ Proj6 :=
    pullback.snd (terminal.from (Spec (CommRingCat.of Ω))) (terminal.from Proj6)
  let prℂ : ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ)) ⟶ Proj6 :=
    pullback.snd (terminal.from (Spec (CommRingCat.of ℂ))) (terminal.from Proj6)
  have hprΩ : prΩ =
      pullback.snd (terminal.from (Spec (CommRingCat.of Ω))) (terminal.from Proj6) := rfl
  have hprℂ : prℂ =
      pullback.snd (terminal.from (Spec (CommRingCat.of ℂ))) (terminal.from Proj6) := rfl
  let toP5Ω : pullback q t ⟶ ProjectiveSpace (Fin 6) (Spec (CommRingCat.of Ω)) :=
    pullback.lift (pullback.snd q t)
      (pullback.fst q t ≫ pullback.fst V.structureMap sA ≫ iP5 ≫ prℂ)
      (terminal.hom_ext _ _)
  have hbaseΩ_comp : toP5Ω ≫
      ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of Ω)) =
      pullback.snd q t := by
    change toP5Ω ≫ pullback.fst (terminal.from (Spec (CommRingCat.of Ω)))
      (terminal.from Proj6) = pullback.snd q t
    dsimp only [toP5Ω]
    exact pullback.lift_fst _ _ _
  have htoP5Ω_snd : toP5Ω ≫ prΩ =
      pullback.fst q t ≫ pullback.fst V.structureMap sA ≫ iP5 ≫ prℂ := by
    change toP5Ω ≫ pullback.snd (terminal.from (Spec (CommRingCat.of Ω)))
      (terminal.from Proj6) =
      pullback.fst q t ≫ pullback.fst V.structureMap sA ≫ iP5 ≫ prℂ
    dsimp only [toP5Ω]
    exact pullback.lift_snd _ _ _
  let pt0 : Spec (CommRingCat.of A) ⟶
      ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A)) :=
    projectiveCoordinatePoint (R := A) (![1, x j] : Fin 2 → A)
      (by
        have h1 : (1 : A) ∈ Ideal.span (Set.range (![1, x j] : Fin 2 → A)) :=
          Ideal.subset_span ⟨0, by simp⟩
        exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  let pt1 : Spec (CommRingCat.of A) ⟶
      ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A)) :=
    projectiveCoordinatePoint (R := A) (![y i, y j] : Fin 2 → A)
      (by
        have h1 : (y j) ∈ Ideal.span (Set.range (![y i, y j] : Fin 2 → A)) :=
          Ideal.subset_span ⟨1, by simp⟩
        have h2 : (y i) ∈ Ideal.span (Set.range (![y i, y j] : Fin 2 → A)) :=
          Ideal.subset_span ⟨0, by simp⟩
        have hdmem : (d : A) ∈ Ideal.span (Set.range (![y i, y j] : Fin 2 → A)) := by
          have h : (d : A) = (-x j) * y i + y j := by rw [hd]; ring
          rw [h]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ (-x j) h2) h1
        exact Ideal.eq_top_of_isUnit_mem _ hdmem (Units.isUnit d))
  have hF0map : F0.map ≫ pullback.fst V.structureMap sA = eqToHom hp ≫ lV := by
    dsimp only [F0]
    exact pullback.lift_fst _ _ _
  have hmark0_eq : F0.curve.marking 0 = hp.symm ▸ pt0 := by
    simpa [F0, P, pt0] using p1TwoMarkedFamily_marking_zero (x j) (y i) (y j) d hd
  have hmark1_eq : F0.curve.marking 1 = hp.symm ▸ pt1 := by
    simpa [F0, P, pt1] using p1TwoMarkedFamily_marking_one (x j) (y i) (y j) d hd
  have transport_comp_all : ∀ {X Y Z : Scheme.{0}} (h : X = Y) (f : Z ⟶ Y),
      (h.symm ▸ f) ≫ eqToHom h = f := by
    intro X Y Z h f
    cases h
    simp
  have hmark0_comp : F0.curve.marking 0 ≫ eqToHom hp = pt0 := by
    rw [hmark0_eq]
    exact transport_comp_all hp pt0
  have hmark1_comp : F0.curve.marking 1 ≫ eqToHom hp = pt1 := by
    rw [hmark1_eq]
    exact transport_comp_all hp pt1
  have hev0 : (F0.pullback t).curve.marking 0 ≫ (F0.pullback t).map ≫
      pullback.fst q t = t ≫ F0.ev 0 := by
    have h := TauCeti.AlgebraicGeometry.PrestableMap.pullback_ev_fst (F := F0) t 0
    rw [← Category.assoc ((F0.pullback t).curve.marking 0) ((F0.pullback t).map)
      (pullback.fst q t)]
    rw [TauCeti.AlgebraicGeometry.PrestableMap.marking_comp_map
      (F := F0.pullback t) 0]
    simpa [q] using h
  have hev1 : (F0.pullback t).curve.marking 1 ≫ (F0.pullback t).map ≫
      pullback.fst q t = t ≫ F0.ev 1 := by
    have h := TauCeti.AlgebraicGeometry.PrestableMap.pullback_ev_fst (F := F0) t 1
    rw [← Category.assoc ((F0.pullback t).curve.marking 1) ((F0.pullback t).map)
      (pullback.fst q t)]
    rw [TauCeti.AlgebraicGeometry.PrestableMap.marking_comp_map
      (F := F0.pullback t) 1]
    simpa [q] using h
  have hev0' : F0.ev 0 ≫ pullback.fst V.structureMap sA ≫ iP5 =
      projectiveCoordinatePoint (R := ℂ) x hx := by
    rw [← TauCeti.AlgebraicGeometry.PrestableMap.marking_comp_map (F := F0) 0]
    rw [Category.assoc]
    rw [← Category.assoc F0.map (pullback.fst V.structureMap sA) iP5]
    rw [hF0map]
    rw [Category.assoc]
    rw [← Category.assoc (F0.curve.marking 0) (eqToHom hp) (lV ≫ iP5)]
    rw [hmark0_comp]
    exact h0
  have hev1' : F0.ev 1 ≫ pullback.fst V.structureMap sA ≫ iP5 =
      projectiveCoordinatePoint (R := ℂ) y hy := by
    rw [← TauCeti.AlgebraicGeometry.PrestableMap.marking_comp_map (F := F0) 1]
    rw [Category.assoc]
    rw [← Category.assoc F0.map (pullback.fst V.structureMap sA) iP5]
    rw [hF0map]
    rw [Category.assoc]
    rw [← Category.assoc (F0.curve.marking 1) (eqToHom hp) (lV ≫ iP5)]
    rw [hmark1_comp]
    exact h1
  have hmark0 : (F0.pullback t).curve.marking 0 ≫ (F0.pullback t).map ≫ toP5Ω =
      projectiveCoordinatePoint (R := Ω) xΩ hxΩ := by
    apply pullback.hom_ext
    · change ((F0.pullback t).curve.marking 0 ≫ (F0.pullback t).map ≫ toP5Ω) ≫
          ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of Ω)) =
        projectiveCoordinatePoint (R := Ω) xΩ hxΩ ≫
          ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of Ω))
      have hmapid : CommRingCat.ofHom (algebraMap Ω Ω) = 𝟙 (CommRingCat.of Ω) := by
        ext a
        simp
      rw [projectiveCoordinatePoint_toBase, hmapid, Spec.map_id]
      calc
        ((F0.pullback t).curve.marking 0 ≫ (F0.pullback t).map ≫ toP5Ω) ≫
            ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of Ω))
            = (F0.pullback t).curve.marking 0 ≫ (F0.pullback t).map ≫
                (toP5Ω ≫ ProjectiveSpace.toBase (Fin 6)
                  (Spec (CommRingCat.of Ω))) := by
                  simp only [Category.assoc]
        _ = (F0.pullback t).curve.marking 0 ≫ (F0.pullback t).map ≫
              pullback.snd q t := by
                  rw [hbaseΩ_comp]
        _ = (F0.pullback t).curve.marking 0 ≫ (F0.pullback t).curve.toBase :=
                  congrArg (fun m => (F0.pullback t).curve.marking 0 ≫ m)
                    (TauCeti.AlgebraicGeometry.PrestableMap.w (self := F0.pullback t))
        _ = 𝟙 (Spec (CommRingCat.of Ω)) := by
                  rw [TauCeti.AlgebraicGeometry.PointedPrestableFamily.marking_comp_toBase]
    · change ((F0.pullback t).curve.marking 0 ≫ (F0.pullback t).map ≫ toP5Ω) ≫
          prΩ =
        projectiveCoordinatePoint (R := Ω) xΩ hxΩ ≫ prΩ
      have hproj : ((F0.pullback t).curve.marking 0 ≫ (F0.pullback t).map ≫ toP5Ω) ≫
          prΩ = t ≫ projectiveCoordinatePoint (R := ℂ) x hx ≫ prℂ := by
        calc
          ((F0.pullback t).curve.marking 0 ≫ (F0.pullback t).map ≫ toP5Ω) ≫ prΩ
              = (F0.pullback t).curve.marking 0 ≫ (F0.pullback t).map ≫
                  (toP5Ω ≫ prΩ) := by
                    simp only [Category.assoc]
          _ = (F0.pullback t).curve.marking 0 ≫ (F0.pullback t).map ≫
                (pullback.fst q t ≫ pullback.fst V.structureMap sA ≫ iP5 ≫ prℂ) := by
                    rw [htoP5Ω_snd]
          _ = ((F0.pullback t).curve.marking 0 ≫ (F0.pullback t).map ≫
                pullback.fst q t) ≫
                (pullback.fst V.structureMap sA ≫ iP5 ≫ prℂ) := by
                    simp only [Category.assoc]
          _ = (t ≫ F0.ev 0) ≫
                (pullback.fst V.structureMap sA ≫ iP5 ≫ prℂ) := by
                    rw [hev0]
          _ = (t ≫ (F0.ev 0 ≫ pullback.fst V.structureMap sA ≫ iP5)) ≫ prℂ := by
                    simp only [Category.assoc]
          _ = (t ≫ projectiveCoordinatePoint (R := ℂ) x hx) ≫ prℂ := by
                    rw [hev0']
          _ = t ≫ projectiveCoordinatePoint (R := ℂ) x hx ≫ prℂ := by
                    rw [Category.assoc]
      rw [hproj]
      have hmap0 : t ≫ projectiveCoordinatePoint (R := ℂ) x hx =
          projectiveCoordinatePoint (R := ℂ) xΩ hxΩ := by
        have hmap' := HodgeAtoms.projectiveCoordinatePoint_map (R := ℂ) (f := φC) x hx hxΩ
        simpa [t, φC, xΩ] using hmap'
      rw [← Category.assoc t (projectiveCoordinatePoint (R := ℂ) x hx) prℂ]
      rw [hmap0]
      obtain ⟨hfC, hptC⟩ := HodgeAtoms.projectiveCoordinatePoint_snd (R := ℂ) xΩ hxΩ
      obtain ⟨hfΩ, hptΩ⟩ := HodgeAtoms.projectiveCoordinatePoint_snd (R := Ω) xΩ hxΩ
      rw [hprℂ, hprΩ]
      exact hptC.trans hptΩ.symm
  have hmark1 : (F0.pullback t).curve.marking 1 ≫ (F0.pullback t).map ≫ toP5Ω =
      projectiveCoordinatePoint (R := Ω) yΩ hyΩ := by
    apply pullback.hom_ext
    · change ((F0.pullback t).curve.marking 1 ≫ (F0.pullback t).map ≫ toP5Ω) ≫
          ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of Ω)) =
        projectiveCoordinatePoint (R := Ω) yΩ hyΩ ≫
          ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of Ω))
      have hmapid : CommRingCat.ofHom (algebraMap Ω Ω) = 𝟙 (CommRingCat.of Ω) := by
        ext a
        simp
      rw [projectiveCoordinatePoint_toBase, hmapid, Spec.map_id]
      calc
        ((F0.pullback t).curve.marking 1 ≫ (F0.pullback t).map ≫ toP5Ω) ≫
            ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of Ω))
            = (F0.pullback t).curve.marking 1 ≫ (F0.pullback t).map ≫
                (toP5Ω ≫ ProjectiveSpace.toBase (Fin 6)
                  (Spec (CommRingCat.of Ω))) := by
                  simp only [Category.assoc]
        _ = (F0.pullback t).curve.marking 1 ≫ (F0.pullback t).map ≫
              pullback.snd q t := by
                  rw [hbaseΩ_comp]
        _ = (F0.pullback t).curve.marking 1 ≫ (F0.pullback t).curve.toBase :=
                  congrArg (fun m => (F0.pullback t).curve.marking 1 ≫ m)
                    (TauCeti.AlgebraicGeometry.PrestableMap.w (self := F0.pullback t))
        _ = 𝟙 (Spec (CommRingCat.of Ω)) := by
                  rw [TauCeti.AlgebraicGeometry.PointedPrestableFamily.marking_comp_toBase]
    · change ((F0.pullback t).curve.marking 1 ≫ (F0.pullback t).map ≫ toP5Ω) ≫
          prΩ =
        projectiveCoordinatePoint (R := Ω) yΩ hyΩ ≫ prΩ
      have hproj : ((F0.pullback t).curve.marking 1 ≫ (F0.pullback t).map ≫ toP5Ω) ≫
          prΩ = t ≫ projectiveCoordinatePoint (R := ℂ) y hy ≫ prℂ := by
        calc
          ((F0.pullback t).curve.marking 1 ≫ (F0.pullback t).map ≫ toP5Ω) ≫ prΩ
              = (F0.pullback t).curve.marking 1 ≫ (F0.pullback t).map ≫
                  (toP5Ω ≫ prΩ) := by
                    simp only [Category.assoc]
          _ = (F0.pullback t).curve.marking 1 ≫ (F0.pullback t).map ≫
                (pullback.fst q t ≫ pullback.fst V.structureMap sA ≫ iP5 ≫ prℂ) := by
                    rw [htoP5Ω_snd]
          _ = ((F0.pullback t).curve.marking 1 ≫ (F0.pullback t).map ≫
                pullback.fst q t) ≫
                (pullback.fst V.structureMap sA ≫ iP5 ≫ prℂ) := by
                    simp only [Category.assoc]
          _ = (t ≫ F0.ev 1) ≫
                (pullback.fst V.structureMap sA ≫ iP5 ≫ prℂ) := by
                    rw [hev1]
          _ = (t ≫ (F0.ev 1 ≫ pullback.fst V.structureMap sA ≫ iP5)) ≫ prℂ := by
                    simp only [Category.assoc]
          _ = (t ≫ projectiveCoordinatePoint (R := ℂ) y hy) ≫ prℂ := by
                    rw [hev1']
          _ = t ≫ projectiveCoordinatePoint (R := ℂ) y hy ≫ prℂ := by
                    rw [Category.assoc]
      rw [hproj]
      have hmap1 : t ≫ projectiveCoordinatePoint (R := ℂ) y hy =
          projectiveCoordinatePoint (R := ℂ) yΩ hyΩ := by
        have hmap' := HodgeAtoms.projectiveCoordinatePoint_map (R := ℂ) (f := φC) y hy hyΩ
        simpa [t, φC, yΩ] using hmap'
      rw [← Category.assoc t (projectiveCoordinatePoint (R := ℂ) y hy) prℂ]
      rw [hmap1]
      obtain ⟨hfC, hptC⟩ := HodgeAtoms.projectiveCoordinatePoint_snd (R := ℂ) yΩ hyΩ
      obtain ⟨hfΩ, hptΩ⟩ := HodgeAtoms.projectiveCoordinatePoint_snd (R := Ω) yΩ hyΩ
      rw [hprℂ, hprΩ]
      exact hptC.trans hptΩ.symm
  have hmap_eq : (F0.pullback t).map ((F0.pullback t).curve.marking 0 default) =
      (F0.pullback t).map ((F0.pullback t).curve.marking 1 default) :=
    hsub ⟨_, rfl⟩ ⟨_, rfl⟩
  have hpt_eq : (projectiveCoordinatePoint (R := Ω) xΩ hxΩ).base default =
      (projectiveCoordinatePoint (R := Ω) yΩ hyΩ).base default := by
    rw [← hmark0, ← hmark1]
    simp only [Scheme.Hom.comp_apply]
    rw [hmap_eq]
  let chart : Spec (CommRingCat.of (MvPolynomial {k : Fin 6 // k ≠ i} Ω)) ⟶
      ProjectiveSpace (Fin 6) (Spec (CommRingCat.of Ω)) :=
    projectiveStandardChart (Fin 6) Ω i
  haveI hchartopen : IsOpenImmersion chart :=
    (HodgeAtoms.projectiveStandardChart_props (Fin 6) Ω i).1
  let gx : MvPolynomial {k : Fin 6 // k ≠ i} Ω →ₐ[Ω] Ω :=
    MvPolynomial.aeval (fun k => xΩ k.1)
  have hxiΩ : xΩ i = 1 := by
    simp [xΩ, hxi]
  have hptx_chart : projectiveCoordinatePoint (R := Ω) xΩ hxΩ =
      Spec.map (CommRingCat.ofHom gx.toRingHom) ≫ chart :=
    (HodgeAtoms.projectiveCoordinatePoint_stdChart (R := Ω) (A := Ω) xΩ hxΩ i).1
      (by rw [hxiΩ]; exact isUnit_one) gx (fun k => by simp [gx, hxiΩ])
  have hmem : (projectiveCoordinatePoint (R := Ω) yΩ hyΩ).base default ∈
      Set.range chart.base := by
    rw [← hpt_eq]
    refine ⟨(Spec.map (CommRingCat.ofHom gx.toRingHom)) default, ?_⟩
    rw [hptx_chart, Scheme.Hom.comp_apply]
  have hyi_notmem : yΩ i ∉ (default : Spec (CommRingCat.of Ω)).asIdeal :=
    (HodgeAtoms.projectiveCoordinatePoint_stdChart (R := Ω) (A := Ω) yΩ hyΩ i).2 default hmem
  have hyi_ne_zero : yΩ i ≠ 0 := by
    intro hzero
    apply hyi_notmem
    rw [hzero]
    exact (default : Spec (CommRingCat.of Ω)).asIdeal.zero_mem
  have hyi_unit : IsUnit (yΩ i) := isUnit_iff_ne_zero.mpr hyi_ne_zero
  let gy : MvPolynomial {k : Fin 6 // k ≠ i} Ω →ₐ[Ω] Ω :=
    MvPolynomial.aeval (fun k => yΩ k.1 / yΩ i)
  have hpty_chart : projectiveCoordinatePoint (R := Ω) yΩ hyΩ =
      Spec.map (CommRingCat.ofHom gy.toRingHom) ≫ chart :=
    (HodgeAtoms.projectiveCoordinatePoint_stdChart (R := Ω) (A := Ω) yΩ hyΩ i).1
      hyi_unit gy (fun k => by
        simpa [gy] using div_mul_cancel₀ (yΩ k.1) hyi_ne_zero)
  have hchart_eq : chart.base ((Spec.map (CommRingCat.ofHom gx.toRingHom)) default) =
      chart.base ((Spec.map (CommRingCat.ofHom gy.toRingHom)) default) := by
    have h := hpt_eq
    rw [hptx_chart, hpty_chart] at h
    simpa only [Scheme.Hom.comp_apply] using h
  have hspec_eq : (Spec.map (CommRingCat.ofHom gx.toRingHom)) default =
      (Spec.map (CommRingCat.ofHom gy.toRingHom)) default := by
    apply chart.isOpenEmbedding.injective
    exact hchart_eq
  have hcomap_eq : PrimeSpectrum.comap gx.toRingHom (default : Spec (CommRingCat.of Ω)) =
      PrimeSpectrum.comap gy.toRingHom (default : Spec (CommRingCat.of Ω)) := by
    have h := hspec_eq
    rw [Spec.map_apply] at h
    rw [Spec.map_apply] at h
    exact h
  let qpoly : MvPolynomial {k : Fin 6 // k ≠ i} Ω :=
    MvPolynomial.X ⟨j, hji⟩ - MvPolynomial.C (xΩ j)
  have hq_gx : gx qpoly = 0 := by
    simp [gx, qpoly]
  have hq_mem_gx : qpoly ∈
      (PrimeSpectrum.comap gx.toRingHom (default : Spec (CommRingCat.of Ω))).asIdeal := by
    change qpoly ∈ Ideal.comap gx.toRingHom
      (default : Spec (CommRingCat.of Ω)).asIdeal
    rw [Ideal.mem_comap]
    change gx qpoly ∈ (default : Spec (CommRingCat.of Ω)).asIdeal
    rw [hq_gx]
    exact (default : Spec (CommRingCat.of Ω)).asIdeal.zero_mem
  have hq_mem_gy : qpoly ∈
      (PrimeSpectrum.comap gy.toRingHom (default : Spec (CommRingCat.of Ω))).asIdeal := by
    rwa [hcomap_eq] at hq_mem_gx
  have hq_gy_mem : gy qpoly ∈ (default : Spec (CommRingCat.of Ω)).asIdeal := by
    have h := hq_mem_gy
    change qpoly ∈ Ideal.comap gy.toRingHom
      (default : Spec (CommRingCat.of Ω)).asIdeal at h
    exact (Ideal.mem_comap).mp h
  have hbot : (default : Spec (CommRingCat.of Ω)).asIdeal = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    by_contra hne
    have htop : (default : Spec (CommRingCat.of Ω)).asIdeal = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ ha (isUnit_iff_ne_zero.mpr hne)
    exact (default : Spec (CommRingCat.of Ω)).isPrime.ne_top htop
  have hgy_zero : gy qpoly = 0 := by
    have hmem_bot : gy qpoly ∈ (⊥ : Ideal Ω) := by
      rw [← hbot]
      exact hq_gy_mem
    exact Ideal.mem_bot.mp hmem_bot
  have hdiv_eq : yΩ j / yΩ i - xΩ j = 0 := by
    simpa [gy, qpoly] using hgy_zero
  have hyj_eq : yΩ j = xΩ j * yΩ i := by
    have h1' : yΩ j / yΩ i = xΩ j := sub_eq_zero.mp hdiv_eq
    have hmul := congrArg (fun z => z * yΩ i) h1'
    rw [div_mul_cancel₀ _ hyi_ne_zero] at hmul
    exact hmul
  have hdzero : yΩ j - xΩ j * yΩ i = 0 := sub_eq_zero.mpr hyj_eq
  have hd_map : yΩ j - xΩ j * yΩ i = algebraMap A Ω (d : A) := by
    rw [hd]
    have hAlg : algebraMap A Ω = φ := rfl
    rw [hAlg]
    simp only [yΩ, xΩ, map_sub, map_mul]
  have hzero : algebraMap A Ω (d : A) = 0 := by
    rw [← hd_map, hdzero]
  exact hunit_ne hzero

end HodgeAtoms
