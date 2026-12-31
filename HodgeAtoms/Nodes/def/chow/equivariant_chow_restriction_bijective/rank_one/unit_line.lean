module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.action
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.char_unit
import Mathlib.AlgebraicGeometry.ResidueField
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.GivenSectionsSlice
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "A1" => (Over.mk (AffineSpace (ULift (Fin 1)) S ↘ S) : Over S)
local notation "split" => Iso.symm (splitTorusOverSpecIso ℂ (ULift (Fin 1)))
local notation "χ₀" => (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ))
local notation "coord" => AffineSpace.coord (Spec (CommRingCat.of ℂ)) (⟨0⟩ : ULift (Fin 1))

/-- A map to the affine line is determined by the pullback of the coordinate. -/
theorem affineLine_hom_ext {U : Over S} {v w : U ⟶ A1}
    (h : v.left.appTop coord = w.left.appTop coord) : v = w := by
  apply Over.OverMorphism.ext
  apply AffineSpace.hom_ext
  · exact v.w.trans w.w.symm
  · intro i
    obtain rfl : i = ⟨0⟩ := Subsingleton.elim _ _
    exact h

/-- A point of the torus multiplies the coordinate of the affine line by its character. -/
theorem characterAct_appTop_coord (χ : ULift (Fin 1) →₀ ℤ) {U : Over S} (g : U ⟶ (T).X)
    (v : U ⟶ A1) :
    letI := characterAct split χ
    (lift g v ≫ γ[(T).X, A1]).left.appTop coord =
      (charUnit split χ g).val * v.left.appTop coord := by
  have h := characterAct_coord split χ g v
  simp only [AffineSpace.homOverEquiv_apply] at h
  exact h

/-- The one-dimensional torus is the open orbit of the point `1` of the affine line on which it
acts by its generating character. -/
theorem exists_unitLine_orbit :
    letI := characterAct split χ₀
    letI := ModObj.regular (T).X
    ∃ (o : (T).X ⟶ A1) (_ : IsModHom (T).X o) (_ : IsOpenImmersion o.left),
      (Set.range o.left : Set (AffineSpace (ULift (Fin 1)) S)) =
        (AffineSpace (ULift (Fin 1)) S).basicOpen coord := by
  letI actA := characterAct split χ₀
  letI actT := ModObj.regular (T).X
  have hbij := HodgeAtoms.bigJFixed_charUnit ℂ
  let o : (T).X ⟶ A1 := Over.homMk
    (AffineSpace.homOfVector (T).X.hom fun _ => (charUnit split χ₀ (𝟙 (T).X)).val)
    (AffineSpace.homOfVector_over _ _)
  have ho : ∀ {U : Over S} (g : U ⟶ (T).X),
      (g ≫ o).left.appTop coord = (charUnit split χ₀ g).val := by
    intro U g
    have h1 := charUnit_comp_val split χ₀ g (𝟙 (T).X)
    rw [Category.comp_id] at h1
    rw [h1, Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    exact congrArg _ (AffineSpace.homOfVector_appTop_coord _ _ _)
  have hmod : IsModHom (T).X o := by
    constructor
    apply affineLine_hom_ext
    have h2 : γ[(T).X, (T).X] = fst (T).X (T).X * snd (T).X (T).X := by
      rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
      rfl
    have h3 : ((T).X ◁ o) ≫ γ[(T).X, A1] =
        lift (fst (T).X (T).X) (snd (T).X (T).X ≫ o) ≫ γ[(T).X, A1] := by
      congr 1
    refine (ho _).trans ?_
    refine Eq.trans ?_ (congrArg (fun w => w.left.appTop coord) h3).symm
    rw [characterAct_appTop_coord, ho, h2, charUnit_mul, Units.val_mul]
  let D := (AffineSpace (ULift (Fin 1)) S).basicOpen coord
  let E : Over S := Over.mk (D.ι ≫ (AffineSpace (ULift (Fin 1)) S ↘ S))
  let j : E ⟶ A1 := Over.homMk D.ι rfl
  have hD : IsUnit (j.left.appTop coord) :=
    Stacks.AlgebraicGeometry.isUnit_appTop_ι_basicOpen _
  obtain ⟨r, hr⟩ := (hbij E).1.2 hD.unit
  have hr' : r ≫ o = j := by
    apply affineLine_hom_ext
    rw [ho]
    exact (congrArg Units.val hr).trans hD.unit_spec
  have hrange : Set.range o.left ⊆ Set.range D.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    have hu : IsUnit (o.left.appTop coord) := by
      have h := ho (𝟙 (T).X)
      rw [Category.id_comp] at h
      rw [h]
      exact Units.isUnit _
    have hx : x ∈ (T).X.left.basicOpen (o.left.appTop coord) := by
      rw [Scheme.basicOpen_of_isUnit _ hu]
      trivial
    exact (Scheme.preimage_basicOpen_top o.left coord).ge hx
  let l : (T).X ⟶ E := Over.homMk (IsOpenImmersion.lift D.ι o.left hrange) (by
    change _ ≫ D.ι ≫ _ = _
    rw [← Category.assoc, IsOpenImmersion.lift_fac]
    exact Over.w o)
  have hl : l ≫ j = o := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  have hlr : l ≫ r = 𝟙 (T).X := by
    apply (hbij (T).X).1.1
    apply Units.ext
    change (charUnit split χ₀ (l ≫ r)).val = (charUnit split χ₀ (𝟙 (T).X)).val
    rw [← ho, ← ho, Category.assoc, hr', hl, Category.id_comp]
  have hrl : r ≫ l = 𝟙 E := by
    have hj : (r ≫ l) ≫ j = 𝟙 E ≫ j := by rw [Category.assoc, hl, hr', Category.id_comp]
    apply Over.OverMorphism.ext
    exact (cancel_mono D.ι).mp (congrArg CommaMorphism.left hj)
  have hiso : IsIso l.left := ⟨r.left, congrArg CommaMorphism.left hlr,
    congrArg CommaMorphism.left hrl⟩
  have hol : o.left = l.left ≫ D.ι := (congrArg CommaMorphism.left hl).symm
  have hopen : IsOpenImmersion o.left := by rw [hol]; infer_instance
  refine ⟨o, hmod, hopen, ?_⟩
  apply Set.Subset.antisymm
  · intro x hx
    exact (Scheme.Opens.range_ι D).le (hrange hx)
  · intro x hx
    refine ⟨r.left ⟨x, hx⟩, ?_⟩
    exact congrArg (fun h : E ⟶ A1 => h.left (show E.left from ⟨x, hx⟩)) hr'

/-- An equivariant section of the affine line, on which the torus acts by its generating
character, is zero: its image contains all points at which the coordinate vanishes. -/
theorem unitLine_zero_of_equivariant [ModObj (T).X (Over.mk (𝟙 S))] :
    letI := characterAct split χ₀
    ∀ (z : Over.mk (𝟙 S) ⟶ A1), IsModHom (T).X z →
      ∀ x : AffineSpace (ULift (Fin 1)) S,
        x ∉ (AffineSpace (ULift (Fin 1)) S).basicOpen coord → x ∈ Set.range z.left := by
  letI actA := characterAct split χ₀
  intro z hz x hx
  let e : Γ(S, ⊤) ≃+* ℂ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv
  let u : Γ(S, ⊤)ˣ := Units.map e.symm.toMonoidHom (Units.mk0 2 two_ne_zero)
  obtain ⟨g, hg⟩ := ((HodgeAtoms.bigJFixed_charUnit ℂ) (Over.mk (𝟙 S))).1.2 u
  have h1 : lift g (𝟙 (Over.mk (𝟙 S))) ≫ γ[(T).X, Over.mk (𝟙 S)] = 𝟙 _ :=
    Over.OverMorphism.ext ((Category.comp_id _).symm.trans (Over.w _))
  have h2 : z = lift g z ≫ γ[(T).X, A1] := by
    have h := congrArg (fun w => lift g (𝟙 (Over.mk (𝟙 S))) ≫ w) hz.smul_hom
    rw [← Category.assoc, h1, Category.id_comp] at h
    refine h.trans ?_
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc]
      exact (congrArg (fun w => lift g (𝟙 _) ≫ w) (whiskerLeft_fst (T).X z)).trans (lift_fst _ _)
    · rw [lift_snd, Category.assoc]
      refine (congrArg (fun w => lift g (𝟙 _) ≫ w) (whiskerLeft_snd (T).X z)).trans ?_
      rw [← Category.assoc, lift_snd, Category.id_comp]
  have h3 : z.left.appTop coord = 0 := by
    have h := congrArg (fun w => w.left.appTop coord) h2
    dsimp only at h
    rw [characterAct_appTop_coord] at h
    have hv : (charUnit split χ₀ g).val = e.symm 2 := congrArg Units.val hg
    rw [hv] at h
    have h' := congrArg e h
    rw [map_mul, e.apply_symm_apply] at h'
    apply e.injective
    rw [map_zero]
    linear_combination -h'
  let f := (AffineSpace (ULift (Fin 1)) S).fromSpecResidueField x
  have h4 : f.appTop coord = 0 := by
    have h5 : (Spec ((AffineSpace (ULift (Fin 1)) S).residueField x)).basicOpen
        (f.appTop coord) = ⊥ := by
      rw [← Scheme.preimage_basicOpen_top]
      apply TopologicalSpace.Opens.ext
      ext y
      refine iff_of_false (fun hy => hx ?_) (fun hy => hy)
      have hy' : f y ∈ (AffineSpace (ULift (Fin 1)) S).basicOpen coord := hy
      rwa [Scheme.fromSpecResidueField_apply] at hy'
    have h6 := (Scheme.isNilpotent_iff_basicOpen_eq_bot (f.appTop coord)).mpr h5
    exact h6.eq_zero
  have h7 : f = (f ≫ (AffineSpace (ULift (Fin 1)) S ↘ S)) ≫ z.left := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc, show z.left ≫ (AffineSpace (ULift (Fin 1)) S ↘ S) = 𝟙 S from Over.w z,
        Category.comp_id]
    · intro i
      obtain rfl : i = ⟨0⟩ := Subsingleton.elim _ _
      rw [h4, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h3, map_zero]
  obtain ⟨y⟩ : Nonempty (Spec ((AffineSpace (ULift (Fin 1)) S).residueField x)) := inferInstance
  refine ⟨(f ≫ (AffineSpace (ULift (Fin 1)) S ↘ S)) y, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← h7]
  exact Scheme.fromSpecResidueField_apply _ _

end HodgeAtoms.Stack
