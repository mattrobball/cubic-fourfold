module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.homology_pi_aux

public section

open CategoryTheory

universe u

namespace HodgeAtoms

/-- Successive coefficient changes on lifted singular cohomology compose. -/
@[blueprint "singular_cohomology_coefficient_change_tower"]
theorem singularCoefficientChange_tower (T : TopCat.{u}) (n : ℕ)
    {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
    (a : T.singularCohomology (ModuleCat.of A (ULift.{u} A)) A
      (ModuleCat.of A (ULift.{u} A)) n) :
    ((singularCoefficientChange g T).1.2 n).hom
      (((singularCoefficientChange f T).1.2 n).hom a) =
        ((singularCoefficientChange (g.comp f) T).1.2 n).hom a := by
  let D := fun (K : Type) [CommRing K] =>
    T.singularCochainComplex (ModuleCat.of K (ULift.{u} K)) K
      (ModuleCat.of K (ULift.{u} K))
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective (D A) n a
  obtain ⟨zf, hf, ef⟩ := coefficientChange_homologyπ_aux f (D A) (D B)
    (singularCoefficientChange f T).1.1 n z
  obtain ⟨zg, hg, eg⟩ := coefficientChange_homologyπ_aux g (D B) (D C)
    (singularCoefficientChange g T).1.1 n zf
  obtain ⟨zfg, hfg, efg⟩ := coefficientChange_homologyπ_aux (g.comp f) (D A) (D C)
    (singularCoefficientChange (g.comp f) T).1.1 n z
  have hfπ : ((singularCoefficientChange f T).1.2 n).hom ((D A).homologyπ n z) =
      (D B).homologyπ n zf := by
    rw [(singularCoefficientChange f T).2.2 n]
    exact ef
  have hgπ : ((singularCoefficientChange g T).1.2 n).hom ((D B).homologyπ n zf) =
      (D C).homologyπ n zg := by
    rw [(singularCoefficientChange g T).2.2 n]
    exact eg
  have hfgπ : ((singularCoefficientChange (g.comp f) T).1.2 n).hom
      ((D A).homologyπ n z) = (D C).homologyπ n zfg := by
    rw [(singularCoefficientChange (g.comp f) T).2.2 n]
    exact efg
  rw [hfπ, hgπ, hfgπ]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  change ((D C).sc n).iCycles.hom zg = ((D C).sc n).iCycles.hom zfg
  rw [hg, hfg, hf]
  apply SSet.chainComplex_hom_ext
  intro σ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx : x = x.down • (ULift.up 1 : ULift.{u} C) := by
    apply ULift.ext
    exact (mul_one x.down).symm
  rw [hx, map_smul, map_smul]
  congr 1
  apply ULift.ext
  let v := ((D A).sc n).iCycles.hom z
  have h₁ := (singularCoefficientChange g T).2.1 n
    (((singularCoefficientChange f T).1.1.f n).hom v) σ
  have h₂ := (singularCoefficientChange f T).2.1 n v σ
  have h₃ := (singularCoefficientChange (g.comp f) T).2.1 n v σ
  exact h₁.trans ((congrArg g h₂).trans h₃.symm)

end HodgeAtoms
