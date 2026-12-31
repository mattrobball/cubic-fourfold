module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_exists
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_trunc
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.trunc_factor
import StacksFrontier.AlgebraicGeometry.Perfect.RelativeExtCanonical.HocolimUnit
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

public section
open CategoryTheory CochainComplex DerivedCategory
universe w
namespace HodgeAtoms

/-- Truncate the target while keeping the source fixed. The quotient of the original
cone factors through the new cone and stays epic in degree minus one. -/
theorem coneSpecialization_truncTarget {B : Type*} [Category* B] [Abelian B]
    [HasDerivedCategory B] [IsGrothendieckAbelian.{w} B]
    {X Y : CochainComplex B ℤ} (d : X ⟶ Y) {T : DerivedCategory B} (θ : Q.obj Y ≅ T)
    {C : B} (ρ : Q.obj (mappingCone d) ⟶ (DerivedCategory.singleFunctor B (-1)).obj C)
    (hρ : Epi ((homologyFunctor B (-1)).map ρ)) :
    ∃ (Y' : CochainComplex B ℤ) (d' : X ⟶ Y')
      (θ' : Q.obj Y' ≅ (TStructure.t.truncGE (-1)).obj T)
      (c : Q.obj (mappingCone d) ⟶ Q.obj (mappingCone d'))
      (ρ' : Q.obj (mappingCone d') ⟶ (DerivedCategory.singleFunctor B (-1)).obj C),
      let p := θ.hom ≫ (TStructure.t.truncGEπ (-1)).app T ≫ θ'.inv
      CoherentConeMap d d' (𝟙 _) p c ∧ c ≫ ρ' = ρ ∧ Epi ((homologyFunctor B (-1)).map ρ') ∧
      IsIso ((TStructure.t.truncGE (-1)).map p) ∧ IsIso ((TStructure.t.truncGE (-1)).map c) := by
  let T' := (TStructure.t.truncGE (-1)).obj T
  obtain ⟨Y',s,hY',hs⟩ := Stacks.Cohomology.MayerVietoris.exists_quasiIso_isKInjective B (Q.objPreimage T')
  let θ' : Q.obj Y' ≅ T' := (asIso (Q.map s)).symm ≪≫ Q.objObjPreimageIso T'
  let p := θ.hom ≫ (TStructure.t.truncGEπ (-1)).app T ≫ θ'.inv
  obtain ⟨d',hd⟩ := IsKInjective.Q_map_surjective X Y' (Q.map d ≫ p)
  obtain ⟨c,hc⟩ := CoherentConeMap.exists_of_comm (f := d) (d := d') (a := 𝟙 _) (b := p)
    (by rw [Category.id_comp,hd])
  have hp (n : ℤ) (hn : -1 ≤ n) : IsIso ((homologyFunctor B n).map p) := by
    have := DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app T hn
    unfold p
    rw [Functor.map_comp,Functor.map_comp]
    infer_instance
  have hi := Stacks.Cohomology.RelativeExtCanonical.isIso_truncGE_map_of_isIso_homologyFunctor_map
    c (-1) (hc.truncIso hp)
  obtain ⟨ρ',he,-⟩ := coneSpecialization_truncFactor c ρ
  refine ⟨Y',d',θ',c,ρ',hc,he,?_,
    Stacks.Cohomology.RelativeExtCanonical.isIso_truncGE_map_of_isIso_homologyFunctor_map p (-1) hp,hi⟩
  rw [← he,Functor.map_comp] at hρ
  exact epi_of_epi ((homologyFunctor B (-1)).map c) _
end HodgeAtoms
