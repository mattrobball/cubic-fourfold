module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.masterNormalChernClass
import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.pull_relation
import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.line_frames_map

public noncomputable section

open Bundle CategoryTheory
open scoped BigOperators Classical

namespace HodgeAtoms

/-- **Grothendieck's relation on a space carrying a line in the pulled-back bundle.** A line
bundle on `X` mapping injectively to `f^* V`, given by nonzero local coordinate vectors `v`,
satisfies `∑ f^* cᵢ(V) ∪ c₁(Λ)^(r-i) = 0`. -/
@[blueprint "master_normal_chern_class_line_frames_relation"]
theorem masterNormalChernClass_relation_of_line_frames
    (B X : Type) [TopologicalSpace B] [TopologicalSpace X]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {ι κ : Type*} (Λ : VectorBundleCore ℂ X ℂ ι) (V : VectorBundleCore ℂ B F κ)
    (f : C(X, B)) (v : ι → κ → X → F)
    (hv : ∀ i j, ContinuousOn (v i j) (Λ.baseSet i ∩ f ⁻¹' V.baseSet j))
    (hv0 : ∀ i j x, x ∈ Λ.baseSet i → f x ∈ V.baseSet j → v i j x ≠ 0)
    (hcomp : ∀ i i' j j' x, x ∈ Λ.baseSet i → x ∈ Λ.baseSet i' → f x ∈ V.baseSet j →
      f x ∈ V.baseSet j' →
      V.coordChange j j' (f x) (v i j x) = Λ.coordChange i i' x (1 : ℂ) • v i' j' x)
    (k : Type) [CommRing k] :
    ∑ i : Fin (Module.finrank ℂ F + 1),
      (DirectSum.map fun n =>
        (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
          (TopCat.ofHom f) n).hom.toAddMonoidHom)
        (masterNormalChernClass B F V.Fiber k i) *
      (DirectSum.of (fun n : ℕ => ((TopCat.of X).singularCohomology (ModuleCat.of k k) k
          (ModuleCat.of k k) n : Type)) 2
        (((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso k (TopCat.of X)).1).hom.hom
          (((singularCoefficientChange.{0} (Int.castRingHom k) (TopCat.of X)).1.2 2).hom
            (TauCeti.lineFirstChernClass ℂ Λ.Fiber (Module.finrank_self ℂ))))) ^
        (Module.finrank ℂ F - i.1) = 0 := by
  have hx1 : ∀ x : X, x ∈ Λ.baseSet (Λ.indexAt x) := fun x => Λ.mem_baseSet_at x
  have hx2 : ∀ x : X, f x ∈ V.baseSet (V.indexAt (f x)) := fun x => V.mem_baseSet_at (f x)
  let w : X → F := fun x => v (Λ.indexAt x) (V.indexAt (f x)) x
  have hw0 : ∀ x, w x ≠ 0 := fun x => hv0 _ _ x (hx1 x) (hx2 x)
  have hT := continuous_line_frames_totalMap B X F Λ V f v w hv fun i j x hi hj =>
    hcomp i (Λ.indexAt x) j (V.indexAt (f x)) x hi (hx1 x) hj (hx2 x)
  obtain ⟨g, hg, hc1⟩ := exists_projectiveBundle_map_of_line B X F Λ V f w hw0 hT
  have hpK := singularClass_change_unlift_pullback_int k (TopCat.ofHom g) _ _ hc1
  exact grothendieck_relation_pullback B k g f
    (SymplecticGeometry.Bundle.ProjectiveBundle.projection ℂ F V.Fiber) hg _ _ hpK
    (Module.finrank ℂ F) (masterNormalChernClass B F V.Fiber k)
    (masterNormalChernClass_spec B F V.Fiber k).2.2

end HodgeAtoms
