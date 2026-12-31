module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.AffineScheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_data

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option quotPrecheck false in
local notation "pb[" f ", " V ", " T ", " e "]" =>
  CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

namespace HodgeAtoms
universe u

/-- A coordinate on an open of a family which parametrizes affine tests locally
on the base also parametrizes arbitrary tests with coordinate different from one. -/
theorem existsUnique_coordinate_lift_of_affine {S X : Scheme.{u}} (π : X ⟶ S)
    (U : X.Opens) (c : Γ(X, U))
    (h : ∀ s : S, ∃ W : S.Opens, s ∈ W ∧ ∀ {T : Scheme.{u}} [IsAffine T] (t : T ⟶ S),
      ⊤ ≤ t ⁻¹ᵁ W → ∀ w : Γ(T, ⊤), IsUnit (w - 1) →
      ∃! m : T ⟶ X, m ≫ π = t ∧ ∃ e : ⊤ ≤ m ⁻¹ᵁ U, pb[m, U, ⊤, e] c = w)
    {T : Scheme.{u}} (t : T ⟶ S) (w : Γ(T, ⊤)) (hw : IsUnit (w - 1)) :
    ∃! m : T ⟶ X, m ≫ π = t ∧ ∃ e : ⊤ ≤ m ⁻¹ᵁ U, pb[m, U, ⊤, e] c = w := by
  classical
  choose W hW lift using h
  have loc {Z : Scheme.{u}} (a : Z ⟶ S) (v : Γ(Z, ⊤)) (hv : IsUnit (v - 1)) (z : Z) :
      ∃ A : Z.Opens, z ∈ A ∧
        ∃! m : A.toScheme ⟶ X, m ≫ π = A.ι ≫ a ∧
          ∃ e : ⊤ ≤ m ⁻¹ᵁ U, pb[m, U, ⊤, e] c = pb[A.ι, ⊤, ⊤, le_top] v := by
    obtain ⟨A, hA, hz, hsub⟩ := exists_isAffineOpen_mem_and_subset
      (show z ∈ a ⁻¹ᵁ W (a z) from hW _)
    have : IsAffine A.toScheme := hA
    have hle : ⊤ ≤ (A.ι ≫ a) ⁻¹ᵁ W (a z) := fun y _ => hsub y.property
    refine ⟨A, hz, lift (a z) (A.ι ≫ a) hle _ ?_⟩
    rw [← map_one (pb[A.ι, ⊤, ⊤, le_top]), ← map_sub]
    exact hv.map _
  have unique {Z : Scheme.{u}} (a : Z ⟶ S) (v : Γ(Z, ⊤)) (hv : IsUnit (v - 1))
      (m n : Z ⟶ X) (hm : m ≫ π = a) (hn : n ≫ π = a)
      (em : ⊤ ≤ m ⁻¹ᵁ U) (en : ⊤ ≤ n ⁻¹ᵁ U)
      (hmv : pb[m, U, ⊤, em] c = v) (hnv : pb[n, U, ⊤, en] c = v) : m = n := by
    choose A hz hl using loc a v hv
    let 𝒰 : Z.OpenCover := Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) Z
      (fun z => (A z).toScheme) (fun z => (A z).ι)
      (fun z => ⟨z, ⟨z, hz z⟩, rfl⟩) (fun z => inferInstance)
    apply 𝒰.hom_ext
    intro (z : Z)
    change (A z).ι ≫ m = (A z).ι ≫ n
    refine (hl z).unique ⟨by rw [Category.assoc, hm], fun y _ => em (show
      (A z).ι y ∈ (⊤ : Z.Opens) from trivial), ?_⟩
      ⟨by rw [Category.assoc, hn], fun y _ => en (show
      (A z).ι y ∈ (⊤ : Z.Opens) from trivial), ?_⟩
    · refine (comp_appLE_top (A z).ι m em _ c).trans ?_
      rw [hmv]
    · refine (comp_appLE_top (A z).ι n en _ c).trans ?_
      rw [hnv]
  choose A hz hl using loc t w hw
  let 𝒰 : T.OpenCover := Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) T
    (fun z => (A z).toScheme) (fun z => (A z).ι)
    (fun z => ⟨z, ⟨z, hz z⟩, rfl⟩) (fun z => inferInstance)
  choose m hp using fun z => (hl z).exists
  have hm (z : T) : m z ≫ π = (A z).ι ≫ t := (hp z).1
  choose em hmc using fun z => (hp z).2
  have compat (i j : T) :
      pullback.fst (A i).ι (A j).ι ≫ m i = pullback.snd (A i).ι (A j).ι ≫ m j := by
    let f := pullback.fst (A i).ι (A j).ι
    let g := pullback.snd (A i).ι (A j).ι
    have eq : f ≫ (A i).ι = g ≫ (A j).ι := pullback.condition
    have hv : IsUnit (pb[f ≫ (A i).ι, ⊤, ⊤, le_top] w - 1) := by
      rw [← map_one (pb[f ≫ (A i).ι, ⊤, ⊤, le_top]), ← map_sub]
      exact hw.map _
    refine unique ((f ≫ (A i).ι) ≫ t) _ hv (f ≫ m i) (g ≫ m j) ?_ ?_
      (fun y _ => em i (show f y ∈ (⊤ : (A i).toScheme.Opens) from trivial))
      (fun y _ => em j (show g y ∈ (⊤ : (A j).toScheme.Opens) from trivial)) ?_ ?_
    · rw [Category.assoc, hm, Category.assoc]
    · rw [eq, Category.assoc, hm, Category.assoc]
    · refine (comp_appLE_top f _ (em i) _ c).trans ?_
      rw [hmc]
      exact (comp_appLE_top f (A i).ι (U := ⊤) le_top le_top w).symm
    · refine (comp_appLE_top g _ (em j) _ c).trans ?_
      rw [hmc, eq]
      exact (comp_appLE_top g (A j).ι (U := ⊤) le_top le_top w).symm
  let l := 𝒰.glueMorphisms m compat
  have glue (z : T) : (A z).ι ≫ l = m z := 𝒰.ι_glueMorphisms m compat z
  have el : ⊤ ≤ l ⁻¹ᵁ U := by
    intro z _
    let y : (A z).toScheme := ⟨z, hz z⟩
    change ((A z).ι ≫ l) y ∈ U
    rw [glue]
    exact em z (show y ∈ (⊤ : (A z).toScheme.Opens) from trivial)
  have hlπ : l ≫ π = t := by
    apply 𝒰.hom_ext
    intro (z : T)
    change (A z).ι ≫ l ≫ π = (A z).ι ≫ t
    rw [← Category.assoc, glue, hm]
  have hlc : pb[l, U, ⊤, el] c = w := by
    refine TopCat.Presheaf.IsSheaf.section_ext (F := T.presheaf) T.sheaf.property (U := op ⊤) ?_
    intro z _
    refine ⟨A z, le_top, hz z, ?_⟩
    apply (opens_appLE_top_bijective (A z)).1
    rw [appLE_functionRestrict, appLE_functionRestrict]
    have e : ⊤ ≤ ((A z).ι ≫ l) ⁻¹ᵁ U := fun y _ =>
      el (show (A z).ι y ∈ (⊤ : T.Opens) from trivial)
    rw [← comp_appLE_top (A z).ι l el e, appLE_top_congr (glue z) e (em z)]
    exact hmc z
  refine ⟨l, ⟨hlπ, el, hlc⟩, ?_⟩
  rintro n ⟨hn, en, hnc⟩
  exact unique t w hw n l hn hlπ en el hnc hlc

end HodgeAtoms
