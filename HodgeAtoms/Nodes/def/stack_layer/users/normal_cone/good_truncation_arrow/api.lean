module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow

/-!
# Interface of the good truncation in degrees zero and one

The cokernel of the arrow which the good truncation in degrees zero and one makes of a cochain
complex is its homology in degree one, naturally in the complex.
-/

public section

set_option autoImplicit false

universe v u

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The projection from the term in degree zero to the source of the truncated arrow. -/
private noncomputable def truncπ (K : CochainComplex A ℤ) :
    K.X 0 ⟶ ((goodTruncationArrow A).obj K).left := cokernel.π (K.d (-1) 0)

/-- The inclusion of the target of the truncated arrow in the term in degree one. -/
private noncomputable def truncι (K : CochainComplex A ℤ) :
    ((goodTruncationArrow A).obj K).right ⟶ K.X 1 := kernel.ι (K.d 1 2)

private instance truncπ_epi (K : CochainComplex A ℤ) : Epi (truncπ K) :=
  inferInstanceAs (Epi (cokernel.π (K.d (-1) 0)))

private instance truncι_mono (K : CochainComplex A ℤ) : Mono (truncι K) :=
  inferInstanceAs (Mono (kernel.ι (K.d 1 2)))

private theorem truncι_d (K : CochainComplex A ℤ) : truncι K ≫ K.d 1 2 = 0 :=
  kernel.condition _

private theorem truncπ_hom_ι (K : CochainComplex A ℤ) :
    truncπ K ≫ ((goodTruncationArrow A).obj K).hom ≫ truncι K = K.d 0 1 := by
  have h : truncπ K ≫ ((goodTruncationArrow A).obj K).hom =
      kernel.lift (K.d 1 2) (K.d 0 1) (K.d_comp_d 0 1 2) := cokernel.π_desc _ _ _
  rw [← Category.assoc, h]
  exact kernel.lift_ι _ _ _

private theorem trunc_map_ι {K L : CochainComplex A ℤ} (f : K ⟶ L) :
    ((goodTruncationArrow A).map f).right ≫ truncι L = truncι K ≫ f.f 1 :=
  kernel.lift_ι _ _ _

/-- The target of the truncated arrow maps to the cycles in degree one. -/
private noncomputable def truncToCycles (K : CochainComplex A ℤ) :
    ((goodTruncationArrow A).obj K).right ⟶ K.cycles 1 :=
  K.liftCycles (truncι K) 2 (by simp) (truncι_d K)

private theorem truncToCycles_i (K : CochainComplex A ℤ) :
    truncToCycles K ≫ K.iCycles 1 = truncι K :=
  K.liftCycles_i (truncι K) 2 (by simp) (truncι_d K)

/-- The cycles in degree one map to the target of the truncated arrow. -/
private noncomputable def truncOfCycles (K : CochainComplex A ℤ) :
    K.cycles 1 ⟶ ((goodTruncationArrow A).obj K).right :=
  kernel.lift (K.d 1 2) (K.iCycles 1) (K.iCycles_d 1 2)

private theorem truncOfCycles_ι (K : CochainComplex A ℤ) :
    truncOfCycles K ≫ truncι K = K.iCycles 1 :=
  kernel.lift_ι _ _ _

/-- The target of the truncated arrow is the cycles in degree one. -/
private noncomputable def truncCycles (K : CochainComplex A ℤ) :
    ((goodTruncationArrow A).obj K).right ≅ K.cycles 1 where
  hom := truncToCycles K
  inv := truncOfCycles K
  hom_inv_id := by
    apply (cancel_mono (truncι K)).1
    rw [Category.assoc, truncOfCycles_ι, truncToCycles_i, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (K.iCycles 1)).1
    rw [Category.assoc, truncToCycles_i, truncOfCycles_ι, Category.id_comp]

private theorem truncCycles_i (K : CochainComplex A ℤ) :
    (truncCycles K).hom ≫ K.iCycles 1 = truncι K :=
  truncToCycles_i K

private theorem truncπ_hom_cycles (K : CochainComplex A ℤ) :
    truncπ K ≫ ((goodTruncationArrow A).obj K).hom ≫ (truncCycles K).hom = K.toCycles 0 1 := by
  apply (cancel_mono (K.iCycles 1)).1
  rw [Category.assoc, Category.assoc, truncCycles_i, truncπ_hom_ι, HomologicalComplex.toCycles_i]

private theorem hom_cycles_homologyπ (K : CochainComplex A ℤ) :
    ((goodTruncationArrow A).obj K).hom ≫ (truncCycles K).hom ≫ K.homologyπ 1 = 0 := by
  apply (cancel_epi (truncπ K)).1
  have h := congrArg (· ≫ K.homologyπ 1) (truncπ_hom_cycles K)
  simp only [Category.assoc, HomologicalComplex.toCycles_comp_homologyπ] at h
  rw [h, comp_zero]

/-- The canonical map from the cokernel of the truncated arrow of a complex to its homology in
degree one: a cycle goes to its homology class. -/
noncomputable def goodTruncationCokernelToHomology (K : CochainComplex A ℤ) :
    cokernel ((goodTruncationArrow A).obj K).hom ⟶ K.homology 1 :=
  cokernel.desc _ ((truncCycles K).hom ≫ K.homologyπ 1) (hom_cycles_homologyπ K)

private theorem goodTruncationCokernelToHomology_π (K : CochainComplex A ℤ) :
    cokernel.π ((goodTruncationArrow A).obj K).hom ≫ goodTruncationCokernelToHomology K =
      (truncCycles K).hom ≫ K.homologyπ 1 :=
  cokernel.π_desc _ _ _

/-- The projection to the cokernel of the truncated arrow followed by the canonical map to homology
sends a cycle to its class. -/
theorem cokernel_π_goodTruncationCokernelToHomology (K : CochainComplex A ℤ) :
    cokernel.π ((goodTruncationArrow A).obj K).hom ≫ goodTruncationCokernelToHomology K =
      K.liftCycles (kernel.ι (K.d 1 2)) 2 (by simp) (kernel.condition (K.d 1 2)) ≫
        K.homologyπ 1 :=
  goodTruncationCokernelToHomology_π K

/-- The canonical map from the cokernel of the truncated arrow of a complex to its homology in
degree one is an isomorphism. -/
instance goodTruncationCokernelToHomology_isIso (K : CochainComplex A ℤ) :
    IsIso (goodTruncationCokernelToHomology K) := by
  let q := cokernel.π ((goodTruncationArrow A).obj K).hom
  have h : K.toCycles 0 1 ≫ (truncCycles K).inv ≫ q = 0 := by
    rw [← truncπ_hom_cycles, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      cokernel.condition, comp_zero]
  let r : K.homology 1 ⟶ cokernel ((goodTruncationArrow A).obj K).hom :=
    (K.homologyIsCokernel 0 1 (by simp)).desc (CokernelCofork.ofπ _ h)
  have hr : K.homologyπ 1 ≫ r = (truncCycles K).inv ≫ q :=
    (K.homologyIsCokernel 0 1 (by simp)).fac (CokernelCofork.ofπ _ h) WalkingParallelPair.one
  have hs := goodTruncationCokernelToHomology_π K
  refine ⟨r, ?_, ?_⟩
  · apply (cancel_epi q).1
    rw [← Category.assoc, hs, Category.assoc, hr, Iso.hom_inv_id_assoc, Category.comp_id]
  · apply (cancel_epi (K.homologyπ 1)).1
    rw [← Category.assoc, hr, Category.assoc, hs, Iso.inv_hom_id_assoc, Category.comp_id]

/-- The canonical map from the cokernel of the truncated arrow to the homology in degree one is
natural in the complex. -/
theorem goodTruncationCokernelToHomology_naturality {K L : CochainComplex A ℤ} (f : K ⟶ L) :
    cokernel.map ((goodTruncationArrow A).obj K).hom ((goodTruncationArrow A).obj L).hom
        ((goodTruncationArrow A).map f).left ((goodTruncationArrow A).map f).right
        ((goodTruncationArrow A).map f).w ≫ goodTruncationCokernelToHomology L =
      goodTruncationCokernelToHomology K ≫ HomologicalComplex.homologyMap f 1 := by
  have hc : ((goodTruncationArrow A).map f).right ≫ (truncCycles L).hom =
      (truncCycles K).hom ≫ HomologicalComplex.cyclesMap f 1 := by
    apply (cancel_mono (L.iCycles 1)).1
    rw [Category.assoc, truncCycles_i, trunc_map_ι, Category.assoc,
      HomologicalComplex.cyclesMap_i, ← Category.assoc, truncCycles_i]
  apply (cancel_epi (cokernel.π ((goodTruncationArrow A).obj K).hom)).1
  have h₁ : cokernel.π ((goodTruncationArrow A).obj K).hom ≫
      cokernel.map ((goodTruncationArrow A).obj K).hom ((goodTruncationArrow A).obj L).hom
        ((goodTruncationArrow A).map f).left ((goodTruncationArrow A).map f).right
        ((goodTruncationArrow A).map f).w =
      ((goodTruncationArrow A).map f).right ≫ cokernel.π ((goodTruncationArrow A).obj L).hom :=
    cokernel.π_desc _ _ _
  rw [← Category.assoc, h₁, Category.assoc, goodTruncationCokernelToHomology_π, ← Category.assoc,
    hc, Category.assoc, ← HomologicalComplex.homologyπ_naturality, ← Category.assoc,
    ← goodTruncationCokernelToHomology_π, Category.assoc]

end HodgeAtoms
