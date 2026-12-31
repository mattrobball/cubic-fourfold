module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_chart
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.puncturedPlaneCoordinate
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineSpace
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.puncturedPlaneCoordinate.api

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits
  MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AlgebraicGeometry Polynomial

namespace HodgeAtoms.SeidelVarietyHelpers

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "A1Over" => Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])))
local notation "𝔸₂" => Over.mk (𝔸(ULift (Fin 2); Sℂ) ↘ Sℂ)

/-- A point lands in the basic open where a function does not vanish at it. -/
theorem mem_basicOpen_of_ptEval_ne_zero {Z : Over Sℂ} (p : 𝟙_ (Over Sℂ) ⟶ Z)
    (f : Γ(Z.left, ⊤)) (h : ptEval p f ≠ 0) (x : Sℂ) :
    (p.left : Sℂ ⟶ Z.left) x ∈ Z.left.basicOpen f := by
  have hu : IsUnit ((p.left : Sℂ ⟶ Z.left).appTop f) := by
    rw [ptEval_apply] at h
    exact (isUnit_map_iff (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv _).mp
      (isUnit_iff_ne_zero.mpr h)
  change x ∈ (p.left : Sℂ ⟶ Z.left) ⁻¹ᵁ Z.left.basicOpen f
  rw [Scheme.preimage_basicOpen_top, Scheme.basicOpen_of_isUnit _ hu]
  trivial

/-- The coordinate functions of the punctured affine plane. -/
def coordP (i : Fin 2) : Γ(puncturedPlane.left, ⊤) :=
  puncturedPlaneOpen.ι.appTop (AffineSpace.coord Sℂ (⟨i⟩ : ULift.{0} (Fin 2)))

theorem ptEval_coordP (u : ComplexPoint puncturedPlane) (i : Fin 2) :
    puncturedPlaneCoordinate u i = ptEval u (coordP i) := by
  rw [puncturedPlaneCoordinate_def, ptEval_apply]
  rfl

/-- Complex points of the punctured plane are the nonzero vectors of `ℂ²`, continuously. -/
theorem exists_puncturePt :
    ∃ Φ : SeidelVector → ComplexPoint puncturedPlane, Continuous Φ ∧
      (∀ v i, ptEval (Φ v) (coordP i) = v.val i) ∧
      (∀ u u' : ComplexPoint puncturedPlane,
        (∀ i, ptEval u (coordP i) = ptEval u' (coordP i)) → u = u') ∧
      ∀ u : ComplexPoint puncturedPlane, ∃ v : SeidelVector,
        ∀ i, ptEval u (coordP i) = v.val i := by
  let ι' : puncturedPlane ⟶ 𝔸₂ := openInclusion 𝔸₂ puncturedPlaneOpen
  have hcoord : ∀ (u : ComplexPoint puncturedPlane) (i : Fin 2),
      ptEval u (coordP i) = affineSpaceEquiv (ULift.{0} (Fin 2)) (u ≫ ι') ⟨i⟩ := by
    intro u i
    rw [ptEval_apply, coordP]
    rfl
  have hmem : ∀ z : ComplexPoint 𝔸₂,
      (∃ i : Fin 2, affineSpaceEquiv (ULift.{0} (Fin 2)) z ⟨i⟩ ≠ 0) →
        z ∈ Point.overOpen (X := 𝔸₂) puncturedPlaneOpen := by
    rintro z ⟨i, hi⟩
    have hne : Nonempty (Sℂ : Scheme.{0}) := inferInstanceAs (Nonempty (PrimeSpectrum ℂ))
    obtain ⟨x⟩ := hne
    have key : ∀ x : Sℂ, (z.left : Sℂ ⟶ (𝔸₂).left) x ∈ (𝔸₂).left.basicOpen
        (AffineSpace.coord Sℂ (⟨i⟩ : ULift.{0} (Fin 2))) := by
      refine mem_basicOpen_of_ptEval_ne_zero (Z := 𝔸₂) z _ ?_
      rw [ptEval_apply]
      exact hi
    have hz : (z.left : Sℂ ⟶ (𝔸₂).left) (IsLocalRing.closedPoint ℂ) ∈ puncturedPlaneOpen :=
      TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i⟩, key _⟩
    exact hz
  have hmemv : ∀ v : SeidelVector, (affineSpaceHomeomorph (ULift.{0} (Fin 2))).symm
      (fun l => v.val l.down) ∈ Point.overOpen (X := 𝔸₂) puncturedPlaneOpen := by
    intro v
    refine hmem _ ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp v.property
    refine ⟨i, ?_⟩
    have h := congrFun ((affineSpaceHomeomorph (ULift.{0} (Fin 2))).apply_symm_apply
      (fun l => v.val l.down)) ⟨i⟩
    exact fun h0 => hi (h.symm.trans h0)
  let Φ : SeidelVector → ComplexPoint puncturedPlane := fun v =>
    (openHomeomorph 𝔸₂ puncturedPlaneOpen).symm ⟨_, hmemv v⟩
  have hΦ : ∀ v, Φ v ≫ ι' = (affineSpaceHomeomorph (ULift.{0} (Fin 2))).symm
      (fun l => v.val l.down) := fun v =>
    congrArg Subtype.val ((openHomeomorph 𝔸₂ puncturedPlaneOpen).apply_symm_apply ⟨_, hmemv v⟩)
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · refine (openHomeomorph 𝔸₂ puncturedPlaneOpen).symm.continuous.comp
      (Continuous.subtype_mk ((affineSpaceHomeomorph (ULift.{0} (Fin 2))).symm.continuous.comp ?_) _)
    refine continuous_pi fun l => (continuous_apply l.down).comp ?_
    exact continuous_subtypeVal
  · intro v i
    rw [hcoord, hΦ]
    exact congrFun ((affineSpaceHomeomorph (ULift.{0} (Fin 2))).apply_symm_apply
      (fun l => v.val l.down)) ⟨i⟩
  · intro u u' h
    have : Mono ι' := by
      have : Mono ι'.left := inferInstanceAs (Mono puncturedPlaneOpen.ι)
      exact Over.mono_of_mono_left _
    refine (cancel_mono ι').mp ((affineSpaceEquiv (ULift.{0} (Fin 2))).injective ?_)
    funext ⟨i⟩
    rw [← hcoord, ← hcoord, h]
  · intro u
    refine ⟨⟨fun i => ptEval u (coordP i), fun h0 => ?_⟩, fun i => rfl⟩
    have hne : Nonempty (Sℂ : Scheme.{0}) := inferInstanceAs (Nonempty (PrimeSpectrum ℂ))
    obtain ⟨x⟩ := hne
    have hx : puncturedPlaneOpen.ι ((u.left : Sℂ ⟶ puncturedPlane.left) x) ∈
        puncturedPlaneOpen :=
      ((u.left : Sℂ ⟶ puncturedPlane.left) x).2
    obtain ⟨⟨i⟩, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    have h1 : (u.left : Sℂ ⟶ puncturedPlane.left) x ∈ puncturedPlane.left.basicOpen (coordP i) := by
      change _ ∈ puncturedPlaneOpen.ι ⁻¹ᵁ (𝔸(ULift.{0} (Fin 2); Sℂ)).basicOpen
        (AffineSpace.coord Sℂ (⟨i⟩ : ULift.{0} (Fin 2))) at hi
      rwa [Scheme.preimage_basicOpen_top] at hi
    have h2 : (u.left : Sℂ ⟶ puncturedPlane.left).appTop (coordP i) = 0 := by
      have h3 : ptEval u (coordP i) = 0 := congrFun h0 i
      rw [ptEval_apply] at h3
      exact (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.injective
        (h3.trans (map_zero _).symm)
    have h4 : x ∈ (u.left : Sℂ ⟶ puncturedPlane.left) ⁻¹ᵁ
        puncturedPlane.left.basicOpen (coordP i) := h1
    rw [Scheme.preimage_basicOpen_top, h2, Scheme.basicOpen_zero] at h4
    exact h4

/-- The coordinate functions of the plane, on `(𝔸² ∖ 0) × Y`. -/
def chartFun (Y : SmoothProjectiveComplexVariety) (i : Fin 2) :
    Γ((puncturedPlane ⊗ Y.over).left, ⊤) :=
  (fst puncturedPlane Y.over).left.appTop (coordP i)

theorem ptEval_chartFun {Y : SmoothProjectiveComplexVariety}
    (r : 𝟙_ (Over Sℂ) ⟶ puncturedPlane ⊗ Y.over) (i : Fin 2) :
    ptEval r (chartFun Y i) = ptEval (r ≫ fst _ _) (coordP i) := by
  rw [ptEval_comp]
  rfl

theorem basicOpen_chartFun_sup (Y : SmoothProjectiveComplexVariety) :
    (puncturedPlane ⊗ Y.over).left.basicOpen (chartFun Y 0) ⊔
      (puncturedPlane ⊗ Y.over).left.basicOpen (chartFun Y 1) = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  have hx : puncturedPlaneOpen.ι ((fst puncturedPlane Y.over).left x) ∈ puncturedPlaneOpen :=
    ((fst puncturedPlane Y.over).left x).2
  obtain ⟨⟨i⟩, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  have h1 : x ∈ (puncturedPlane ⊗ Y.over).left.basicOpen (chartFun Y i) := by
    change _ ∈ puncturedPlaneOpen.ι ⁻¹ᵁ (𝔸(ULift.{0} (Fin 2); Sℂ)).basicOpen
      (AffineSpace.coord Sℂ (⟨i⟩ : ULift.{0} (Fin 2))) at hi
    rw [Scheme.preimage_basicOpen_top] at hi
    change x ∈ (puncturedPlane ⊗ Y.over).left.basicOpen
      ((fst puncturedPlane Y.over).left.appTop (coordP i))
    rw [← Scheme.preimage_basicOpen_top]
    exact hi
  fin_cases i
  · exact Or.inl h1
  · exact Or.inr h1

variable {k : ℤ} {Y : SmoothProjectiveComplexVariety} [ModObj (T₁).X Y.over]
  [MulAction ℂˣ (ComplexPoint Y.over)]

/-- Over `{vᵢ ≠ 0}`, `(𝔸² ∖ 0) × Y` is `𝔾ₘ × (𝔸¹ × Y)` by `(v, y) ↦ (vᵢ, vⱼ / vᵢ, vᵢ ^ (-k) y)`. -/
theorem exists_chartIso
    (hA : ∀ (g : 𝟙_ (Over Sℂ) ⟶ (T₁).X) (y : ComplexPoint Y.over),
      lift g y ≫ ModObj.smul (M := (T₁).X) (X := Y.over) =
        torusPt (ULift.{0} (Fin 1)) g ⟨0⟩ • y)
    (i j : Fin 2) (hij : i ≠ j) :
    ∃ e : openScheme (puncturedPlane ⊗ Y.over)
          ((puncturedPlane ⊗ Y.over).left.basicOpen (chartFun Y i)) ≅
        (T₁).X ⊗ (A1Over ⊗ Y.over),
      ∀ w : 𝟙_ (Over Sℂ) ⟶ openScheme (puncturedPlane ⊗ Y.over)
          ((puncturedPlane ⊗ Y.over).left.basicOpen (chartFun Y i)),
        ∃ s : ℂˣ, (s : ℂ) = ptEval (w ≫ openInclusion _ _) (chartFun Y i) ∧
          w ≫ e.hom = lift ((torusPt (ULift.{0} (Fin 1))).symm fun _ => s)
            (lift (a1Pt (ptEval (w ≫ openInclusion _ _) (chartFun Y j) * (s⁻¹ : ℂˣ)))
              (s ^ (-k) • (w ≫ openInclusion _ _ ≫ snd _ _ : ComplexPoint Y.over))) := by
  let U : (puncturedPlane ⊗ Y.over).left.Opens :=
    (puncturedPlane ⊗ Y.over).left.basicOpen (chartFun Y i)
  let Z : Over Sℂ := openScheme (puncturedPlane ⊗ Y.over) U
  let ιZ : Z ⟶ puncturedPlane ⊗ Y.over := openInclusion _ _
  have : IsOpenImmersion jT.left := isOpenImmersion_jT
  have : Smooth (A1Over).hom := smooth_A1Over
  have : Smooth (T₁).X.hom := smooth_torus_one
  have : Smooth Y.over.hom := Y.smooth
  have : IsProjective Y.structureMap := Y.projective
  have : IsProper Y.over.hom := inferInstanceAs (IsProper Y.structureMap)
  have : Smooth puncturedPlane.hom :=
    inferInstanceAs (Smooth (puncturedPlaneOpen.ι ≫ (𝔸(ULift.{0} (Fin 2); Sℂ) ↘ Sℂ)))
  have : IsSeparated puncturedPlane.hom :=
    inferInstanceAs (IsSeparated (puncturedPlaneOpen.ι ≫ (𝔸(ULift.{0} (Fin 2); Sℂ) ↘ Sℂ)))
  have : IsSeparated (T₁).X.hom := by
    have hj : jT.left ≫ (A1Over).hom = (T₁).X.hom := Over.w jT
    have : IsSeparated (A1Over).hom :=
      inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X]))))
    rw [← hj]
    infer_instance
  have hsep : ∀ (A B : Over Sℂ) [IsSeparated A.hom] [IsSeparated B.hom],
      IsSeparated (A ⊗ B).hom := by
    intro A B _ _
    change IsSeparated (pullback.fst A.hom B.hom ≫ A.hom)
    infer_instance
  have : IsSeparated (A1Over).hom :=
    inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X]))))
  have : Smooth (puncturedPlane ⊗ Y.over).hom := smooth_tensor_hom _ _
  have : IsSeparated (puncturedPlane ⊗ Y.over).hom := hsep _ _
  have : Smooth (A1Over ⊗ Y.over).hom := smooth_tensor_hom _ _
  have : IsSeparated (A1Over ⊗ Y.over).hom := hsep _ _
  have : Smooth ((T₁).X ⊗ (A1Over ⊗ Y.over)).hom := smooth_tensor_hom _ _
  have : IsSeparated ((T₁).X ⊗ (A1Over ⊗ Y.over)).hom := hsep _ _
  have : Smooth Z.hom := inferInstanceAs (Smooth (U.ι ≫ (puncturedPlane ⊗ Y.over).hom))
  -- the map from the open piece
  let d : Fin 2 → Γ(Z.left, ⊤) := fun l => ιZ.left.appTop (chartFun Y l)
  have hu : IsUnit (d i) := isUnit_appTop_of_mem U.ι (chartFun Y i) fun z => z.2
  let t : Z ⟶ (T₁).X := unitToTorus Z (d i) hu
  let a : Z ⟶ A1Over := a1Of Z (d j * (hu.unit⁻¹ : (Γ(Z.left, ⊤))ˣ))
  let y' : Z ⟶ Y.over :=
    lift (t ≫ (TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) (-k)).hom.hom) (ιZ ≫ snd _ _) ≫
      ModObj.smul (M := (T₁).X) (X := Y.over)
  let e : Z ⟶ (T₁).X ⊗ (A1Over ⊗ Y.over) := lift t (lift a y')
  -- the inverse map
  let R : Over Sℂ := (T₁).X ⊗ (A1Over ⊗ Y.over)
  let g : Γ(R.left, ⊤) := a1Fun (fst (T₁).X (A1Over ⊗ Y.over) ≫ jT)
  let q : Γ(R.left, ⊤) := a1Fun (snd (T₁).X (A1Over ⊗ Y.over) ≫ fst _ _)
  have hg : IsUnit g := isUnit_a1Fun_jT _
  let vec : ULift.{0} (Fin 2) → Γ(R.left, ⊤) := fun l => if l.down = i then g else q * g
  let m : R.left ⟶ 𝔸(ULift.{0} (Fin 2); Sℂ) := AffineSpace.homOfVector R.hom vec
  have hmS : m ≫ (𝔸(ULift.{0} (Fin 2); Sℂ) ↘ Sℂ) = R.hom := AffineSpace.homOfVector_over _ _
  have hm : ∀ l, m.appTop (AffineSpace.coord Sℂ l) = vec l := fun l =>
    AffineSpace.homOfVector_appTop_coord _ _ l
  have : IsOpenImmersion puncturedPlaneOpen.ι :=
    Scheme.Opens.instIsOpenImmersionι puncturedPlaneOpen
  have hmr : Set.range m ⊆ Set.range puncturedPlaneOpen.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i⟩, ?_⟩
    change z ∈ m ⁻¹ᵁ (𝔸(ULift.{0} (Fin 2); Sℂ)).basicOpen
      (AffineSpace.coord Sℂ (⟨i⟩ : ULift.{0} (Fin 2)))
    have h1 : vec ⟨i⟩ = g := ite_eq_left rfl
    rw [Scheme.preimage_basicOpen_top, hm, h1, Scheme.basicOpen_of_isUnit _ hg]
    trivial
  let lm : R.left ⟶ puncturedPlaneOpen.toScheme :=
    IsOpenImmersion.lift puncturedPlaneOpen.ι m hmr
  have hlm : lm ≫ puncturedPlaneOpen.ι = m := IsOpenImmersion.lift_fac _ _ _
  let m1 : R ⟶ puncturedPlane := Over.homMk lm (by
    change lm ≫ puncturedPlaneOpen.ι ≫ (𝔸(ULift.{0} (Fin 2); Sℂ) ↘ Sℂ) = R.hom
    rw [← Category.assoc, hlm]
    exact hmS)
  have hm1 : ∀ l : Fin 2, m1.left.appTop (coordP l) = vec ⟨l⟩ := by
    intro l
    change lm.appTop (puncturedPlaneOpen.ι.appTop
      (AffineSpace.coord Sℂ (⟨l⟩ : ULift.{0} (Fin 2)))) = vec ⟨l⟩
    rw [← hm, ← hlm, Scheme.Hom.comp_appTop]
    rfl
  let yc : R ⟶ Y.over :=
    lift (fst _ _ ≫ (TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) k).hom.hom) (snd _ _ ≫ snd _ _) ≫
      ModObj.smul (M := (T₁).X) (X := Y.over)
  let r : R ⟶ puncturedPlane ⊗ Y.over := lift m1 yc
  have hr : ∀ l : Fin 2, r.left.appTop (chartFun Y l) = vec ⟨l⟩ := by
    intro l
    have h1 : r ≫ fst _ _ = m1 := lift_fst _ _
    rw [← hm1, ← h1]
    rfl
  have hrr : Set.range r.left ⊆ Set.range U.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    change z ∈ r.left ⁻¹ᵁ (puncturedPlane ⊗ Y.over).left.basicOpen (chartFun Y i)
    have h1 : vec ⟨i⟩ = g := ite_eq_left rfl
    rw [Scheme.preimage_basicOpen_top, hr, h1, Scheme.basicOpen_of_isUnit _ hg]
    trivial
  let inv : R ⟶ Z := Over.homMk (IsOpenImmersion.lift U.ι r.left hrr) (by
    change IsOpenImmersion.lift U.ι r.left hrr ≫ U.ι ≫ (puncturedPlane ⊗ Y.over).hom = R.hom
    rw [IsOpenImmersion.lift_fac_assoc]
    exact Over.w r)
  have hinv : inv ≫ ιZ = r := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  -- values on complex points
  have he : ∀ w : 𝟙_ (Over Sℂ) ⟶ Z,
      ∃ s : ℂˣ, (s : ℂ) = ptEval (w ≫ ιZ) (chartFun Y i) ∧
        w ≫ e = lift ((torusPt (ULift.{0} (Fin 1))).symm fun _ => s)
          (lift (a1Pt (ptEval (w ≫ ιZ) (chartFun Y j) * (s⁻¹ : ℂˣ)))
            (s ^ (-k) • (w ≫ ιZ ≫ snd _ _ : ComplexPoint Y.over))) := by
    intro w
    have hd : ∀ l, ptEval w (d l) = ptEval (w ≫ ιZ) (chartFun Y l) := fun l => by
      rw [ptEval_comp]
    let s : ℂˣ := Units.map (ptEval w : Γ(Z.left, ⊤) →* ℂ) hu.unit
    have hs : (s : ℂ) = ptEval w (d i) := rfl
    refine ⟨s, hs.trans (hd i), ?_⟩
    have ht : torusPt (ULift.{0} (Fin 1)) (w ≫ t) ⟨0⟩ = s := by
      apply Units.ext
      rw [hs, ← a1Coord_jT, Category.assoc, unitToTorus_jT, a1Coord_comp, a1Fun_a1Of]
    have ht' : w ≫ t = (torusPt (ULift.{0} (Fin 1))).symm fun _ => s := by
      apply (torusPt (ULift.{0} (Fin 1))).injective
      rw [MulEquiv.apply_symm_apply]
      funext ⟨l⟩
      rw [Subsingleton.elim l 0]
      exact ht
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, lift_fst, ht']
    · rw [Category.assoc, lift_snd, lift_snd]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, lift_fst]
        refine a1_point_ext ?_
        rw [a1Coord_comp, a1Fun_a1Of, map_mul, a1Coord_a1Pt, hd]
        congr 1
      · rw [Category.assoc, lift_snd, lift_snd]
        have h1 : w ≫ y' = lift ((w ≫ t) ≫
              (TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) (-k)).hom.hom) (w ≫ ιZ ≫ snd _ _) ≫
            ModObj.smul (M := (T₁).X) (X := Y.over) := by
          rw [← Category.assoc, comp_lift, Category.assoc]
        rw [h1, hA, torusPt_powEnd, ht]
  have hinvpt : ∀ p : 𝟙_ (Over Sℂ) ⟶ R,
      ptEval (p ≫ r) (chartFun Y i) = (torusPt (ULift.{0} (Fin 1)) (p ≫ fst _ _) ⟨0⟩ : ℂ) ∧
      ptEval (p ≫ r) (chartFun Y j) = a1Coord (p ≫ snd _ _ ≫ fst _ _) *
        (torusPt (ULift.{0} (Fin 1)) (p ≫ fst _ _) ⟨0⟩ : ℂ) ∧
      (p ≫ r ≫ snd _ _ : ComplexPoint Y.over) =
        torusPt (ULift.{0} (Fin 1)) (p ≫ fst _ _) ⟨0⟩ ^ k •
          (p ≫ snd _ _ ≫ snd _ _ : ComplexPoint Y.over) := by
    intro p
    have hgp : ptEval p g = (torusPt (ULift.{0} (Fin 1)) (p ≫ fst _ _) ⟨0⟩ : ℂ) := by
      rw [← a1Coord_jT, Category.assoc, a1Coord_comp]
    have hqp : ptEval p q = a1Coord (p ≫ snd _ _ ≫ fst _ _) := by
      rw [a1Coord_comp]
    have hvi : vec ⟨i⟩ = g := ite_eq_left rfl
    have hvj : vec ⟨j⟩ = q * g := ite_eq_right hij.symm
    refine ⟨?_, ?_, ?_⟩
    · rw [ptEval_comp, hr, hvi, hgp]
    · rw [ptEval_comp, hr, hvj, map_mul, hgp, hqp]
    · have h1 : p ≫ r ≫ snd _ _ = lift ((p ≫ fst _ _) ≫
            (TauCeti.SplitTorus.powEnd ℂ (ULift (Fin 1)) k).hom.hom) (p ≫ snd _ _ ≫ snd _ _) ≫
          ModObj.smul (M := (T₁).X) (X := Y.over) := by
        have h2 : r ≫ snd _ _ = yc := lift_snd _ _
        rw [h2, ← Category.assoc, comp_lift, Category.assoc]
      rw [h1, hA, torusPt_powEnd]
  have h1 : e ≫ inv = 𝟙 Z := by
    have : Mono ιZ := by
      have : Mono ιZ.left := inferInstanceAs (Mono U.ι)
      exact Over.mono_of_mono_left _
    refine (cancel_mono ιZ).mp ?_
    rw [Category.assoc, hinv, Category.id_comp]
    refine hom_ext_points _ _ fun w => ?_
    obtain ⟨s, hs, hw⟩ := he w
    obtain ⟨_, _, _, hinj, _⟩ := exists_puncturePt
    rw [← Category.assoc, hw]
    obtain ⟨hi, hj, hy⟩ := hinvpt (lift ((torusPt (ULift.{0} (Fin 1))).symm fun _ => s)
      (lift (a1Pt (ptEval (w ≫ ιZ) (chartFun Y j) * (s⁻¹ : ℂˣ)))
        (s ^ (-k) • (w ≫ ιZ ≫ snd _ _ : ComplexPoint Y.over))))
    simp only [lift_fst, lift_snd, lift_snd_assoc, MulEquiv.apply_symm_apply, a1Coord_a1Pt]
      at hi hj hy
    refine CartesianMonoidalCategory.hom_ext _ _ (hinj _ _ fun l => ?_) ?_
    · rw [← ptEval_chartFun, ← ptEval_chartFun]
      have hl : l = i ∨ l = j := by omega
      rcases hl with rfl | rfl
      · rw [hi, hs]
      · rw [hj, Units.inv_mul_cancel_right]
    · rw [Category.assoc, hy, smul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul,
        Category.assoc]
  have h2 : inv ≫ e = 𝟙 R := by
    refine hom_ext_points _ _ fun p => ?_
    rw [Category.comp_id, ← Category.assoc]
    obtain ⟨s, hs, hw⟩ := he (p ≫ inv)
    obtain ⟨hi, hj, hy⟩ := hinvpt p
    have hpr : (p ≫ inv) ≫ ιZ = p ≫ r := by rw [Category.assoc, hinv]
    have hpr' : (p ≫ inv) ≫ ιZ ≫ snd _ _ = p ≫ r ≫ snd _ _ := by
      rw [← Category.assoc, hpr, Category.assoc]
    rw [hpr] at hs
    have hs' : s = torusPt (ULift.{0} (Fin 1)) (p ≫ fst _ _) ⟨0⟩ := Units.ext (hs.trans hi)
    rw [hw, hpr, hpr', hj, hy, hs', Units.mul_inv_cancel_right, smul_smul, ← zpow_add,
      neg_add_cancel, zpow_zero, one_smul]
    have hT : ((torusPt (ULift.{0} (Fin 1))).symm
        fun _ => torusPt (ULift.{0} (Fin 1)) (p ≫ fst _ _) ⟨0⟩) = p ≫ fst _ _ := by
      apply (torusPt (ULift.{0} (Fin 1))).injective
      rw [MulEquiv.apply_symm_apply]
      funext ⟨l⟩
      rw [Subsingleton.elim l 0]
    rw [hT]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst]
    · rw [lift_snd]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [lift_fst, Category.assoc]
        exact a1_point_ext (a1Coord_a1Pt _)
      · rw [lift_snd, Category.assoc]
  exact ⟨⟨e, inv, h1, h2⟩, he⟩

variable (G : SeidelGluedData k Y)

/-- The quotient morphism `(𝔸² ∖ 0) × Y ⟶ E_k(Y)`, smooth and surjective, with its values on
complex points. -/
theorem exists_quotientMap
    (hA : ∀ (g : 𝟙_ (Over Sℂ) ⟶ (T₁).X) (y : ComplexPoint Y.over),
      lift g y ≫ ModObj.smul (M := (T₁).X) (X := Y.over) =
        torusPt (ULift.{0} (Fin 1)) g ⟨0⟩ • y) :
    ∃ q : puncturedPlane ⊗ Y.over ⟶ G.gluedOver, Smooth q.left ∧ Surjective q.left ∧
      (∀ (r : 𝟙_ (Over Sℂ) ⟶ puncturedPlane ⊗ Y.over) (s : ℂˣ),
        (s : ℂ) = ptEval r (chartFun Y 0) →
          r ≫ q = ptInl G (ptEval r (chartFun Y 1) * (s⁻¹ : ℂˣ))
            (s ^ (-k) • (r ≫ snd _ _ : ComplexPoint Y.over))) ∧
      (∀ (r : 𝟙_ (Over Sℂ) ⟶ puncturedPlane ⊗ Y.over) (s : ℂˣ),
        (s : ℂ) = ptEval r (chartFun Y 1) →
          r ≫ q = ptInr G (ptEval r (chartFun Y 0) * (s⁻¹ : ℂˣ))
            (s ^ (-k) • (r ≫ snd _ _ : ComplexPoint Y.over))) := by
  let Q : Over Sℂ := puncturedPlane ⊗ Y.over
  let U : Fin 2 → Q.left.Opens := fun i => Q.left.basicOpen (chartFun Y i)
  let inc : ∀ i, openScheme Q (U i) ⟶ Q := fun i => openInclusion _ _
  have hinc : ∀ i, IsOpenImmersion (inc i).left := fun i =>
    inferInstanceAs (IsOpenImmersion (U i).ι)
  have := hinc 0
  have := hinc 1
  obtain ⟨e0, he0⟩ := exists_chartIso (k := k) hA 0 1 (by decide)
  obtain ⟨e1, he1⟩ := exists_chartIso (k := k) hA 1 0 (by decide)
  let f0 : openScheme Q (U 0) ⟶ G.gluedOver := e0.hom ≫ snd _ _ ≫ inlO G
  let f1 : openScheme Q (U 1) ⟶ G.gluedOver := e1.hom ≫ snd _ _ ≫ inrO G
  have hf0 : ∀ (w : 𝟙_ (Over Sℂ) ⟶ openScheme Q (U 0)) (s : ℂˣ),
      (s : ℂ) = ptEval (w ≫ inc 0) (chartFun Y 0) →
        w ≫ f0 = ptInl G (ptEval (w ≫ inc 0) (chartFun Y 1) * (s⁻¹ : ℂˣ))
          (s ^ (-k) • (w ≫ inc 0 ≫ snd _ _ : ComplexPoint Y.over)) := by
    intro w s hs
    obtain ⟨s', hs', hw⟩ := he0 w
    obtain rfl : s' = s := Units.ext (hs'.trans hs.symm)
    change w ≫ e0.hom ≫ snd _ _ ≫ inlO G = _
    rw [← Category.assoc, hw, lift_snd_assoc, lift_a1Pt_inlO]
  have hf1 : ∀ (w : 𝟙_ (Over Sℂ) ⟶ openScheme Q (U 1)) (s : ℂˣ),
      (s : ℂ) = ptEval (w ≫ inc 1) (chartFun Y 1) →
        w ≫ f1 = ptInr G (ptEval (w ≫ inc 1) (chartFun Y 0) * (s⁻¹ : ℂˣ))
          (s ^ (-k) • (w ≫ inc 1 ≫ snd _ _ : ComplexPoint Y.over)) := by
    intro w s hs
    obtain ⟨s', hs', hw⟩ := he1 w
    obtain rfl : s' = s := Units.ext (hs'.trans hs.symm)
    change w ≫ e1.hom ≫ snd _ _ ≫ inrO G = _
    rw [← Category.assoc, hw, lift_snd_assoc, lift_a1Pt_inrO]
  have : Smooth Y.over.hom := Y.smooth
  have : Smooth puncturedPlane.hom :=
    inferInstanceAs (Smooth (puncturedPlaneOpen.ι ≫ (𝔸(ULift.{0} (Fin 2); Sℂ) ↘ Sℂ)))
  have : Smooth Q.hom := smooth_tensor_hom _ _
  have : Smooth G.gluedOver.hom := G.smooth_glued
  have : IsProper G.gluedOver.hom := G.isProper_glued
  have hcover : Set.range (inc 0).left ∪ Set.range (inc 1).left = Set.univ := by
    change Set.range (U 0).ι ∪ Set.range (U 1).ι = Set.univ
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    exact congrArg (fun V : Q.left.Opens => (V : Set Q.left)) (basicOpen_chartFun_sup Y)
  obtain ⟨q, hq0, hq1⟩ := exists_hom_of_immersions (inc 0) (inc 1) hcover f0 f1 (by
    intro w0 w1 h
    obtain ⟨s, hs, -⟩ := he0 w0
    obtain ⟨t, ht, -⟩ := he1 w1
    change (s : ℂ) = ptEval (w0 ≫ inc 0) (chartFun Y 0) at hs
    change (t : ℂ) = ptEval (w1 ≫ inc 1) (chartFun Y 1) at ht
    have h' : w1 ≫ inc 1 ≫ snd _ _ = w0 ≫ inc 0 ≫ snd puncturedPlane Y.over := by
      rw [← Category.assoc, ← h, Category.assoc]
    rw [hf0 w0 s hs, hf1 w1 t ht, h', ← h]
    rw [← h] at ht
    refine (ptInl_eq_ptInr_iff G hA _ _ _ _).mpr ⟨t * s⁻¹, ?_, ?_, ?_⟩
    · rw [← ht, Units.val_mul]
    · rw [← hs, mul_inv_rev, inv_inv, Units.val_mul]
    · rw [smul_smul, mul_zpow, inv_zpow, mul_assoc, inv_mul_cancel, mul_one])
  have hne : Nonempty (Sℂ : Scheme.{0}) := inferInstanceAs (Nonempty (PrimeSpectrum ℂ))
  obtain ⟨x⟩ := hne
  have hfac : ∀ (i : Fin 2) (r : 𝟙_ (Over Sℂ) ⟶ Q), ptEval r (chartFun Y i) ≠ 0 →
      ∃ w : 𝟙_ (Over Sℂ) ⟶ openScheme Q (U i), w ≫ inc i = r := by
    intro i r hr
    have := hinc i
    refine exists_factor_point (inc i) r x ?_
    change _ ∈ Set.range (U i).ι
    rw [Scheme.Opens.range_ι]
    exact mem_basicOpen_of_ptEval_ne_zero r _ hr x
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · have : Smooth (T₁).X.hom := smooth_torus_one
    have hsnd : Smooth (snd (T₁).X (A1Over ⊗ Y.over)).left :=
      inferInstanceAs (Smooth (pullback.snd (T₁).X.hom (A1Over ⊗ Y.over).hom))
    have := isOpenImmersion_inlO G
    have := isOpenImmersion_inrO G
    have h0 : Smooth ((inc 0).left ≫ q.left) := by
      have h : (inc 0).left ≫ q.left = e0.hom.left ≫ (snd (T₁).X (A1Over ⊗ Y.over)).left ≫ (inlO G).left :=
        congrArg Over.Hom.left hq0
      have : IsIso e0.hom.left := (Over.forget Sℂ).map_isIso e0.hom
      rw [h]
      infer_instance
    have h1 : Smooth ((inc 1).left ≫ q.left) := by
      have h : (inc 1).left ≫ q.left = e1.hom.left ≫ (snd (T₁).X (A1Over ⊗ Y.over)).left ≫ (inrO G).left :=
        congrArg Over.Hom.left hq1
      have : IsIso e1.hom.left := (Over.forget Sℂ).map_isIso e1.hom
      rw [h]
      infer_instance
    have : IsZariskiLocalAtSource (@Smooth.{0}) := HasRingHomProperty.instIsZariskiLocalAtSource
    let W : Bool → Q.left.Opens := fun b => cond b (U 0) (U 1)
    have hW : TopologicalSpace.IsOpenCover W := by
      change ⨆ b, W b = ⊤
      rw [iSup_bool_eq]
      exact basicOpen_chartFun_sup Y
    refine IsZariskiLocalAtSource.of_openCover (Q.left.openCoverOfIsOpenCover W hW) fun b => ?_
    cases b
    · exact h1
    · exact h0
  · refine ⟨fun z => ?_⟩
    have hsec : ∀ (e : openScheme Q (U 0) ≅ (T₁).X ⊗ (A1Over ⊗ Y.over))
        (e' : openScheme Q (U 1) ≅ (T₁).X ⊗ (A1Over ⊗ Y.over)),
        ∃ σ : A1Over ⊗ Y.over ⟶ (T₁).X ⊗ (A1Over ⊗ Y.over),
          σ ≫ snd _ _ = 𝟙 _ := fun _ _ =>
      ⟨lift (toUnit _ ≫ η[(T₁).X]) (𝟙 _), lift_snd _ _⟩
    obtain ⟨σ, hσ⟩ := hsec e0 e1
    have hz : z ∈ Set.range (inlO G).left ∪ Set.range (inrO G).left := by
      rw [range_inlO_union_inrO]
      trivial
    rcases hz with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · have h : σ ≫ e0.inv ≫ inc 0 ≫ q = inlO G := by
        rw [hq0]
        change σ ≫ e0.inv ≫ e0.hom ≫ snd _ _ ≫ inlO G = inlO G
        rw [Iso.inv_hom_id_assoc, ← Category.assoc, hσ, Category.id_comp]
      exact ⟨(σ ≫ e0.inv ≫ inc 0).left a, congrArg (fun f => f.left a)
        (show (σ ≫ e0.inv ≫ inc 0) ≫ q = inlO G by simpa only [Category.assoc] using h)⟩
    · have h : σ ≫ e1.inv ≫ inc 1 ≫ q = inrO G := by
        rw [hq1]
        change σ ≫ e1.inv ≫ e1.hom ≫ snd _ _ ≫ inrO G = inrO G
        rw [Iso.inv_hom_id_assoc, ← Category.assoc, hσ, Category.id_comp]
      exact ⟨(σ ≫ e1.inv ≫ inc 1).left a, congrArg (fun f => f.left a)
        (show (σ ≫ e1.inv ≫ inc 1) ≫ q = inrO G by simpa only [Category.assoc] using h)⟩
  · intro r s hs
    obtain ⟨w, rfl⟩ := hfac 0 r (hs ▸ s.ne_zero)
    rw [Category.assoc, hq0, hf0 w s hs, Category.assoc]
  · intro r s hs
    obtain ⟨w, rfl⟩ := hfac 1 r (hs ▸ s.ne_zero)
    rw [Category.assoc, hq1, hf1 w s hs, Category.assoc]

/-- The Seidel space of a compact space is compact. -/
theorem compactSpace_seidelSpace (k : ℤ) (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [CompactSpace Z] : CompactSpace (SeidelSpace k Z) := by
  have hmk : Continuous fun p : SeidelVector × Z => seidelMk k p.1 p.2 := continuous_quotient_mk'
  have : CompactSpace (Metric.sphere (0 : Fin 2 → ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let g : Metric.sphere (0 : Fin 2 → ℂ) 1 → SeidelVector := fun w =>
    ⟨w.1, fun h => by
      have hw : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
      rw [h, norm_zero] at hw
      exact zero_ne_one hw⟩
  have hg : Continuous g := Continuous.subtype_mk continuous_subtypeVal _
  refine Function.Surjective.compactSpace
    (f := fun p : Metric.sphere (0 : Fin 2 → ℂ) 1 × Z => seidelMk k (g p.1) p.2)
    (hmk.comp ((hg.comp continuous_fst).prodMk continuous_snd)) ?_
  intro x
  refine Quotient.inductionOn x fun p => ?_
  obtain ⟨v, y⟩ := p
  have hn : ‖v.val‖ ≠ 0 := norm_ne_zero_iff.mpr v.property
  let s : ℂˣ := Units.mk0 ((‖v.val‖ : ℂ)⁻¹) (inv_ne_zero (Complex.ofReal_ne_zero.mpr hn))
  have hs : (s • v).val ∈ Metric.sphere (0 : Fin 2 → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    change ‖(‖v.val‖ : ℂ)⁻¹ • v.val‖ = 1
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hn]
  exact ⟨(⟨_, hs⟩, s ^ k • y), seidelMk_smul k s v y⟩

/-- The quotient morphism and the identification of the Seidel space with the complex points. -/
theorem exists_quotient [T2Space (ComplexPoint G.gluedOver)]
    (hA : ∀ (g : 𝟙_ (Over Sℂ) ⟶ (T₁).X) (y : ComplexPoint Y.over),
      lift g y ≫ ModObj.smul (M := (T₁).X) (X := Y.over) =
        torusPt (ULift.{0} (Fin 1)) g ⟨0⟩ • y) :
    ∃ (q : puncturedPlane ⊗ Y.over ⟶ G.gluedOver)
      (points : SeidelSpace k (ComplexPoint Y.over) ≃ₜ ComplexPoint G.gluedOver),
      Smooth q.left ∧ Surjective q.left ∧
      (∀ (u : ComplexPoint puncturedPlane) (y : ComplexPoint Y.over) (v : SeidelVector),
        (∀ i, v.val i = puncturedPlaneCoordinate u i) →
          Point.map q (lift u y) = points (seidelMk k v y)) ∧
      (∀ (v : SeidelVector) (y : ComplexPoint Y.over) (s : ℂˣ), (s : ℂ) = v.val 0 →
        points (seidelMk k v y) = ptInl G (v.val 1 * (s⁻¹ : ℂˣ)) (s ^ (-k) • y)) ∧
      (∀ (v : SeidelVector) (y : ComplexPoint Y.over) (s : ℂˣ), (s : ℂ) = v.val 1 →
        points (seidelMk k v y) = ptInr G (v.val 0 * (s⁻¹ : ℂˣ)) (s ^ (-k) • y)) := by
  obtain ⟨q, hsm, hsurj, h0, h1⟩ := exists_quotientMap G hA
  obtain ⟨P, hPc, hPv, hPinj, hPsurj⟩ := exists_puncturePt
  let Φ : SeidelVector → ComplexPoint Y.over → ComplexPoint G.gluedOver := fun v y =>
    Point.map q (lift (P v) y)
  have hchart : ∀ (v : SeidelVector) (y : ComplexPoint Y.over) (i : Fin 2),
      ptEval (lift (P v) y : 𝟙_ (Over Sℂ) ⟶ puncturedPlane ⊗ Y.over) (chartFun Y i) =
        v.val i := by
    intro v y i
    rw [ptEval_chartFun, lift_fst, hPv]
  have F0 : ∀ (v : SeidelVector) (y : ComplexPoint Y.over) (s : ℂˣ), (s : ℂ) = v.val 0 →
      Φ v y = ptInl G (v.val 1 * (s⁻¹ : ℂˣ)) (s ^ (-k) • y) := by
    intro v y s hs
    refine (h0 (lift (P v) y) s (hs.trans (hchart v y 0).symm)).trans ?_
    rw [hchart, lift_snd]
  have F1 : ∀ (v : SeidelVector) (y : ComplexPoint Y.over) (s : ℂˣ), (s : ℂ) = v.val 1 →
      Φ v y = ptInr G (v.val 0 * (s⁻¹ : ℂˣ)) (s ^ (-k) • y) := by
    intro v y s hs
    refine (h1 (lift (P v) y) s (hs.trans (hchart v y 1).symm)).trans ?_
    rw [hchart, lift_snd]
  have hsmul : ∀ (s : ℂˣ) (v : SeidelVector) (i : Fin 2), (s • v).val i = (s : ℂ) * v.val i :=
    fun _ _ _ => rfl
  have hne : ∀ v : SeidelVector, v.val 0 = 0 → v.val 1 ≠ 0 := by
    intro v hv hv1
    apply v.property
    funext i
    fin_cases i
    · exact hv
    · exact hv1
  have hinvar : ∀ (t : ℂˣ) (v : SeidelVector) (y : ComplexPoint Y.over),
      Φ (t • v) (t ^ k • y) = Φ v y := by
    intro t v y
    have hy : ∀ s : ℂˣ, (t * s) ^ (-k) • t ^ k • y = s ^ (-k) • y := by
      intro s
      rw [smul_smul, mul_zpow, mul_comm (t ^ (-k)), mul_assoc, ← zpow_add, neg_add_cancel,
        zpow_zero, mul_one]
    have hc : ∀ (s : ℂˣ) (c : ℂ), (t : ℂ) * c * (((t * s)⁻¹ : ℂˣ) : ℂ) = c * (s⁻¹ : ℂˣ) := by
      intro s c
      rw [mul_inv, Units.val_mul]
      calc (t : ℂ) * c * ((t⁻¹ : ℂˣ) * (s⁻¹ : ℂˣ))
          = ((t : ℂ) * (t⁻¹ : ℂˣ)) * (c * (s⁻¹ : ℂˣ)) := by ring
        _ = c * (s⁻¹ : ℂˣ) := by rw [Units.mul_inv, one_mul]
    by_cases hv : v.val 0 = 0
    · let s : ℂˣ := Units.mk0 _ (hne v hv)
      have hs : (s : ℂ) = v.val 1 := rfl
      rw [F1 v y s hs, F1 (t • v) _ (t * s) (by rw [hsmul, Units.val_mul, hs]), hy, hsmul, hc]
    · let s : ℂˣ := Units.mk0 _ hv
      have hs : (s : ℂ) = v.val 0 := rfl
      rw [F0 v y s hs, F0 (t • v) _ (t * s) (by rw [hsmul, Units.val_mul, hs]), hy, hsmul, hc]
  let f : SeidelSpace k (ComplexPoint Y.over) → ComplexPoint G.gluedOver :=
    Quotient.lift (fun p : SeidelVector × ComplexPoint Y.over => Φ p.1 p.2) (by
      rintro ⟨a, y⟩ ⟨b, y'⟩ ⟨s, hs⟩
      obtain rfl : s • b = a := congrArg Prod.fst hs
      obtain rfl : (s ^ k : ℂˣ) • y' = y := congrArg Prod.snd hs
      exact hinvar s b y')
  have hf : ∀ v y, f (seidelMk k v y) = Φ v y := fun _ _ => rfl
  have hL : Continuous fun p : SeidelVector × ComplexPoint Y.over =>
      (lift (C := Over Sℂ) (P p.1) p.2 : ComplexPoint (puncturedPlane ⊗ Y.over)) :=
    Continuous.comp
      (g := fun p : ComplexPoint puncturedPlane × ComplexPoint Y.over =>
        (lift (C := Over Sℂ) p.1 p.2 : ComplexPoint (puncturedPlane ⊗ Y.over)))
      (f := fun p : SeidelVector × ComplexPoint Y.over => (P p.1, p.2))
      (continuous_liftPt puncturedPlane Y.over) ((hPc.comp continuous_fst).prodMk continuous_snd)
  have hfc : Continuous f := by
    refine Continuous.quotient_lift ?_ _
    exact Continuous.comp
      (g := fun z : ComplexPoint (puncturedPlane ⊗ Y.over) => Point.map q z)
      (f := fun p : SeidelVector × ComplexPoint Y.over =>
        (lift (C := Over Sℂ) (P p.1) p.2 : ComplexPoint (puncturedPlane ⊗ Y.over)))
      (Point.continuous_map q) hL
  have hfsurj : Function.Surjective f := by
    intro z
    rcases exists_pt G z with ⟨a, y, rfl⟩ | ⟨b, y, rfl⟩
    · let v : SeidelVector := ⟨![1, a], fun h => one_ne_zero (congrFun h 0)⟩
      refine ⟨seidelMk k v y, ?_⟩
      rw [hf, F0 v y 1 rfl]
      simp [v]
    · let v : SeidelVector := ⟨![b, 1], fun h => one_ne_zero (congrFun h 1)⟩
      refine ⟨seidelMk k v y, ?_⟩
      rw [hf, F1 v y 1 rfl]
      simp [v]
  have hsame : ∀ (s : ℂˣ) (v v' : SeidelVector) (y y' : ComplexPoint Y.over),
      (∀ i, v.val i = (s : ℂ) * v'.val i) → y = s ^ k • y' →
        seidelMk k v y = seidelMk k v' y' := by
    intro s v v' y y' hv hy
    have : v = s • v' := Subtype.ext (funext fun i => (hv i).trans (hsmul s v' i).symm)
    rw [this, hy, seidelMk_smul]
  have hyy : ∀ (s t : ℂˣ) (y y' : ComplexPoint Y.over), s ^ (-k) • y = t ^ (-k) • y' →
      y = (s * t⁻¹) ^ k • y' := by
    intro s t y y' h
    have h' := congrArg (fun z => s ^ k • z) h
    simp only [smul_smul] at h'
    rw [← zpow_add, add_neg_cancel, zpow_zero, one_smul] at h'
    rw [h', mul_zpow, inv_zpow']
  have hfinj : Function.Injective f := by
    intro x x'
    refine Quotient.inductionOn₂ x x' fun p p' h => ?_
    obtain ⟨v, y⟩ := p
    obtain ⟨v', y'⟩ := p'
    change Φ v y = Φ v' y' at h
    change seidelMk k v y = seidelMk k v' y'
    have hmixed : ∀ (v v' : SeidelVector) (y y' : ComplexPoint Y.over), v.val 0 ≠ 0 →
        v'.val 0 = 0 → Φ v y ≠ Φ v' y' := by
      intro v v' y y' hv hv' h
      rw [F0 v y (Units.mk0 _ hv) rfl, F1 v' y' (Units.mk0 _ (hne v' hv')) rfl] at h
      obtain ⟨s, -, hs, -⟩ := (ptInl_eq_ptInr_iff G hA _ _ _ _).mp h
      rw [hv', zero_mul] at hs
      exact (s⁻¹).ne_zero hs.symm
    by_cases hv : v.val 0 = 0
    · by_cases hv' : v'.val 0 = 0
      · let s : ℂˣ := Units.mk0 _ (hne v hv)
        let t : ℂˣ := Units.mk0 _ (hne v' hv')
        rw [F1 v y s rfl, F1 v' y' t rfl] at h
        obtain ⟨-, h2⟩ := ptInr_injective G h
        refine hsame (s * t⁻¹) _ _ _ _ (fun i => ?_) (hyy s t y y' h2)
        fin_cases i
        · change v.val 0 = _ * v'.val 0
          rw [hv, hv', mul_zero]
        · change (s : ℂ) = ((s * t⁻¹ : ℂˣ) : ℂ) * (t : ℂ)
          rw [← Units.val_mul, inv_mul_cancel_right]
      · exact absurd h.symm (hmixed v' v y' y hv' hv)
    · by_cases hv' : v'.val 0 = 0
      · exact absurd h (hmixed v v' y y' hv hv')
      · let s : ℂˣ := Units.mk0 _ hv
        let t : ℂˣ := Units.mk0 _ hv'
        rw [F0 v y s rfl, F0 v' y' t rfl] at h
        obtain ⟨h1', h2⟩ := ptInl_injective G h
        refine hsame (s * t⁻¹) _ _ _ _ (fun i => ?_) (hyy s t y y' h2)
        fin_cases i
        · change (s : ℂ) = ((s * t⁻¹ : ℂˣ) : ℂ) * (t : ℂ)
          rw [← Units.val_mul, inv_mul_cancel_right]
        · change v.val 1 = ((s * t⁻¹ : ℂˣ) : ℂ) * v'.val 1
          have h3 := congrArg (fun c => c * (s : ℂ)) h1'
          simp only [Units.inv_mul_cancel_right] at h3
          rw [h3, Units.val_mul]
          ring
  have : IsProjective Y.over.hom := Y.projective
  have := compactSpace_seidelSpace k (ComplexPoint Y.over)
  let points : SeidelSpace k (ComplexPoint Y.over) ≃ₜ ComplexPoint G.gluedOver :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfinj, hfsurj⟩) hfc
  have hp : ∀ x, points x = f x := fun _ => rfl
  refine ⟨q, points, hsm, hsurj, ?_, ?_, ?_⟩
  · intro u y v huv
    have hu : u = P v := by
      refine hPinj _ _ fun i => ?_
      rw [hPv, ← ptEval_coordP, huv]
    rw [hp, hf, hu]
  · intro v y s hs
    rw [hp, hf, F0 v y s hs]
  · intro v y s hs
    rw [hp, hf, F1 v y s hs]

end HodgeAtoms.SeidelVarietyHelpers
