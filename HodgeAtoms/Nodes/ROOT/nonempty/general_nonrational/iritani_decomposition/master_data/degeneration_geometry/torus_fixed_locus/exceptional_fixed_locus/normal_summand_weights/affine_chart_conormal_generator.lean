module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.AlgebraicGeometry.Modules.Tilde
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_chart_cotangent_conormal_iso_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_chart_cotangent_conormal_ideal_section

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry TensorProduct

namespace HodgeAtoms

universe u

/-- The affine comparison `v^*(I/I²) ≅ (A.Cotangent)~` of
`affineChartCotangentConormalIsoExists`, in iterated-pullback form: it sends the `v`-pullback,
restricted to the whole chart, of the conormal class on `i⁻¹ U` of the ideal section given by a
kernel element `x` to the class of `x` in the cotangent module. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.affine_chart_conormal_generator"]
theorem affineChartConormalGenerator
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {S W P : Scheme.{u}} {i : W ⟶ P} [IsClosedImmersion i]
    (p : P ⟶ S) (aS : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion aS]
    (A : Algebra.Extension.{u} R B)
    (a : Spec (CommRingCat.of A.Ring) ⟶ P) [IsOpenImmersion a]
    (v : Spec (CommRingCat.of B) ⟶ W)
    (ha : a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A.Ring)) ≫ aS)
    (hA : IsPullback v (Spec.map (CommRingCat.ofHom (algebraMap A.Ring B))) i a)
    (hle : (⊤ : (Spec (CommRingCat.of B)).Opens) ≤
      v ⁻¹ᵁ (i ⁻¹ᵁ (a ''ᵁ (⊤ : (Spec (CommRingCat.of A.Ring)).Opens)))) :
    let U := a ''ᵁ (⊤ : (Spec (CommRingCat.of A.Ring)).Opens)
    let eA := (a.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of A.Ring)).commRingCatIsoToRingEquiv
    let A₁ := ModuleCat.of B A.Cotangent
    ∃ e₁ : (Scheme.Modules.pullback v).obj i.conormal.obj ≅ tilde A₁,
        ∀ x : A.ker,
          e₁.hom.app ⊤ (v.pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ U) ⊤ hle
            (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ U)
              (i.pullbackSections i.ker.sheaf U (i.ker.sectionMk (eA.symm x.1)
                (HodgeAtoms.affineChartCotangentConormalIdealSection p aS A a v ha hA x))))) =
            tilde.toOpen (R := CommRingCat.of B) A₁ ⊤ (Algebra.Extension.Cotangent.mk x) := by
  intro U eA A₁
  have hI : ∀ x : A.ker, eA.symm x.1 ∈ i.ker.sections U :=
    HodgeAtoms.affineChartCotangentConormalIdealSection p aS A a v ha hA
  obtain ⟨e₁, he₁⟩ := HodgeAtoms.affineChartCotangentConormalIsoExists p aS A a v ha hA hI
  refine ⟨e₁, fun x => ?_⟩
  refine Eq.trans ?_ (he₁ x)
  congr 1
  let sx : Γ(i.ker.sheaf, U) := i.ker.sectionMk (eA.symm x.1) (hI x)
  change _ = ((Scheme.Modules.pullback v).map i.conormalObjIsoPullbackKer.inv).app ⊤
    (((Scheme.Modules.pullbackComp v i).inv.app i.ker.sheaf).app ⊤
      (((Scheme.Modules.pullback (v ≫ i)).obj i.ker.sheaf).presheaf.map (homOfLE hle).op
        (((Scheme.Modules.pullbackPushforwardAdjunction (v ≫ i)).unit.app i.ker.sheaf).app U sx)))
  have hpull : ((Scheme.Modules.pullback (v ≫ i)).obj i.ker.sheaf).presheaf.map (homOfLE hle).op
      (((Scheme.Modules.pullbackPushforwardAdjunction (v ≫ i)).unit.app i.ker.sheaf).app U sx) =
      (v ≫ i).pullbackSectionsLE i.ker.sheaf U ⊤ (hle.trans (Set.preimage_mono le_rfl)) sx := by
    rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]; rfl
  rw [hpull, Scheme.Hom.pullbackSectionsLE_comp i i.ker.sheaf U v (i ⁻¹ᵁ U) le_rfl hle sx,
    Scheme.Hom.pullbackSectionsLE_self]
  exact (Scheme.Hom.pullbackSectionsLE_naturality v _ (i ⁻¹ᵁ U) ⊤ hle
    i.conormalObjIsoPullbackKer.inv _).symm

end HodgeAtoms
